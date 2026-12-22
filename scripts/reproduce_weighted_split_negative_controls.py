#!/usr/bin/env python3
"""Fresh fail-closed Lean controls for weighted_split-59b5a4963b.

Valid counterexamples disprove weakened/altered statements, not the target.
Separate isolated modules verify that an injected axiom is visible and that
sorry or a mutated target hypothesis fails the strict compile. No control
imports or modifies the pinned target module.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
REPO = Path(os.environ.get("BEWEISE_REPO", str(ROOT.parent / "beweise-repo")))
PACKAGES = ROOT.parent / "math-verify" / ".lake" / "packages"
LEAN = ROOT.parent / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0-rc4" / "bin" / "lean"
EVIDENCE = ROOT / "data/proof-atlas/evidence/weighted_split_59b5a4963b_0bf3722"
CONTROLS = EVIDENCE / "negative-controls"
INPUTS = CONTROLS / "reproduction-inputs.json"
TARGET_INPUTS = EVIDENCE / "reproduction-inputs.json"
PIN = ROOT / "data/proof-atlas/kernel-exports/weighted_split.jsonl"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def run(command: list[str], cwd: Path, env: dict[str, str]) -> subprocess.CompletedProcess:
    return subprocess.run(command, cwd=cwd, env=env, text=True, capture_output=True, check=False)


def public_text(text: str, build: Path) -> str:
    for path, replacement in ((str(build), "<build>"), (str(REPO), "<repo>"),
                              (str(ROOT), "<portal>"), (str(ROOT.parent), "<workspace>")):
        text = text.replace(path, replacement)
    text = re.sub(r"/[t]mp/[^\s:]+", "<tmp>", text)
    require(not re.search(r"/[h]ome/|/[t]mp/|/[r]oot/", text), "private path remained in public log")
    require("\u00ad" not in text and not re.search(r"[\u0400-\u04FF]|[\u3000-\u9FFF\uAC00-\uD7AF]", text),
            "problematic character in public log")
    return text


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, help="new output directory relative to portal root")
    args = parser.parse_args()
    out = ROOT / args.out
    require(not out.exists(), "output directory already exists; fresh directory required")
    out.mkdir(parents=True)

    inputs = json.loads(INPUTS.read_text(encoding="utf-8"))
    target_inputs = json.loads(TARGET_INPUTS.read_text(encoding="utf-8"))
    require(inputs["unit"] == "weighted_split-59b5a4963b", "wrong controls unit")
    require(target_inputs["officialStatus"] == "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2", "target inputs not official/frozen")
    require(sha(Path(__file__).resolve()) == inputs["scriptSha256"], "controls script hash mismatch")
    require(sha(TARGET_INPUTS) == inputs["targetInputsSha256"], "target fixed inputs changed")
    require(LEAN.is_file(), "pinned Lean binary missing")
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    require(head == inputs["sourceCommit"] == target_inputs["sourceCommit"], "source HEAD moved")
    version = run([str(LEAN), "--version"], ROOT, os.environ.copy())
    require(version.returncode == 0 and inputs["toolchain"]["leanVersion"] in version.stdout,
            "Lean toolchain mismatch")

    caches: list[Path] = []
    for name, revision in inputs["packageRevisions"].items():
        package = (PACKAGES / name).resolve()
        require(package.is_dir(), f"package missing: {name}")
        actual = subprocess.check_output(
            ["git", "-c", f"safe.directory={package}", "-C", str(package), "rev-parse", "HEAD"],
            text=True).strip()
        require(actual == revision, f"package revision mismatch: {name}")
        cache = package / ".lake" / "build" / "lib" / "lean"
        if cache.is_dir() and any(cache.rglob("*.olean")):
            caches.append(cache)
    require(caches, "no package olean caches found")

    sources: dict[str, Path] = {}
    for name, fixed in inputs["sources"].items():
        path = CONTROLS / fixed["file"]
        require(sha(path) == fixed["sha256"], f"control source hash mismatch: {name}")
        sources[name] = path
    target_source = REPO / target_inputs["sources"]["target"]["path"]
    require(sha(target_source) == target_inputs["sources"]["target"]["sha256"], "target source changed")
    original = target_source.read_text(encoding="utf-8")
    old = "(hS : 0 ≤ SΦ)"
    new = "(hS : SΦ ≤ 0)"
    require(original.count(old) == 1, "target hypothesis mutation anchor is not unique")
    require(sources["brokenTarget"].read_text(encoding="utf-8") == original.replace(old, new),
            "broken target is not exactly the one-hypothesis coefficient mutation")
    for name in ("counterexamples", "contamination", "sorryControl", "brokenTarget"):
        text = sources[name].read_text(encoding="utf-8")
        require("import EnergyReduction" not in text and "weighted_split-59b5a4963b" not in text,
                f"control imports or references target unit: {name}")

    names = inputs["controls"]["expectedCounterexampleNames"]
    probe_text = "import Counterexamples\n" + "".join(
        f"#print axioms WeightedSplitControls.{name}\n" for name in names)
    (out / "CounterexampleAxiomProbe.lean").write_text(probe_text, encoding="utf-8")
    contamination_probe = "import Contamination\n#print axioms weightedSplitContaminated\n"
    (out / "ContaminationAxiomProbe.lean").write_text(contamination_probe, encoding="utf-8")

    artifacts: dict[str, str] = {}
    exit_codes: dict[str, int] = {}
    with tempfile.TemporaryDirectory(prefix="weighted-split-controls-") as temporary:
        temp = Path(temporary)

        def environment(build: Path) -> dict[str, str]:
            env = os.environ.copy()
            env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *caches]))
            env["LEAN_SYSROOT"] = str(LEAN.parent.parent)
            env["PATH"] = str(LEAN.parent) + os.pathsep + env.get("PATH", "")
            return env

        def compile_module(key: str, module: str, source: Path) -> tuple[subprocess.CompletedProcess, Path, str]:
            build = temp / key
            build.mkdir()
            shutil.copyfile(source, build / f"{module}.lean")
            compiled = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o",
                            f"{module}.olean", f"{module}.lean"], build, environment(build))
            log = (f"=== {module} ===\nexitCode={compiled.returncode}\n"
                   + public_text(compiled.stdout + compiled.stderr, build))
            (out / f"{key}-compile.log").write_text(log, encoding="utf-8")
            artifacts[f"{key}CompileLog"] = sha(out / f"{key}-compile.log")
            artifacts[f"{key}Source"] = sha(source)
            exit_codes[key] = compiled.returncode
            return compiled, build, log

        compiled, build, log = compile_module("counterexamples", "Counterexamples", sources["counterexamples"])
        require(compiled.returncode == 0, "valid counterexamples did not compile")
        require((build / "Counterexamples.olean").is_file(), "counterexample olean missing")
        log += "ENDE 0\n"
        (out / "counterexamples-compile.log").write_text(log, encoding="utf-8")
        artifacts["counterexamplesCompileLog"] = sha(out / "counterexamples-compile.log")
        artifacts["counterexamplesOlean"] = sha(build / "Counterexamples.olean")
        shutil.copyfile(out / "CounterexampleAxiomProbe.lean", build / "CounterexampleAxiomProbe.lean")
        probed = run([str(LEAN), "CounterexampleAxiomProbe.lean"], build, environment(build))
        probe_log = public_text(probed.stdout + probed.stderr, build)
        (out / "counterexamples-axiom-probe.log").write_text(probe_log, encoding="utf-8")
        artifacts["counterexamplesAxiomProbeLog"] = sha(out / "counterexamples-axiom-probe.log")
        artifacts["counterexampleProbeSource"] = sha(out / "CounterexampleAxiomProbe.lean")
        exit_codes["counterexampleProbe"] = probed.returncode
        require(probed.returncode == 0, "counterexample axiom probe failed")
        lines = [line for line in probe_log.splitlines() if "depends on axioms" in line]
        require(len(lines) == len(names), "incomplete counterexample axiom coverage")
        require("sorryAx" not in probe_log, "sorryAx in counterexample probe")
        allowed = set(inputs["controls"]["allowedAxioms"])
        covered: dict[str, set[str]] = {}
        for line in lines:
            match = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
            require(match is not None, "unparseable counterexample axiom line")
            covered[match.group(1)] = {x.strip() for x in match.group(2).split(",") if x.strip()}
        for name in names:
            full = f"WeightedSplitControls.{name}"
            require(full in covered, f"missing counterexample axiom line: {full}")
            require(covered[full] <= allowed, f"non-whitelisted counterexample axiom: {full}")

        contaminated, _, contamination_log = compile_module("contamination", "Contamination", sources["contamination"])
        require(contaminated.returncode == 0, "isolated contamination module should compile so the audit can reject it")
        require("weightedSplitArchiveContamination" in contamination_log,
                "injected axiom not visible in compile-time #print axioms")
        contamination_build = temp / "contamination"
        shutil.copyfile(out / "ContaminationAxiomProbe.lean", contamination_build / "ContaminationAxiomProbe.lean")
        contamination_probed = run([str(LEAN), "ContaminationAxiomProbe.lean"], contamination_build,
                                   environment(contamination_build))
        contamination_probe_log = public_text(contamination_probed.stdout + contamination_probed.stderr,
                                               contamination_build)
        (out / "contamination-axiom-probe.log").write_text(contamination_probe_log, encoding="utf-8")
        artifacts["contaminationAxiomProbeLog"] = sha(out / "contamination-axiom-probe.log")
        artifacts["contaminationProbeSource"] = sha(out / "ContaminationAxiomProbe.lean")
        exit_codes["contaminationProbe"] = contamination_probed.returncode
        require(contamination_probed.returncode == 0, "contamination probe execution failed")
        require("weightedSplitContaminated" in contamination_probe_log
                and "weightedSplitArchiveContamination" in contamination_probe_log,
                "contamination probe did not detect injected axiom")
        detected = {x.strip() for x in re.search(r"depends on axioms: \[([^\]]*)\]", contamination_probe_log).group(1).split(",")}
        require(not detected <= allowed, "audit whitelist failed to reject injected axiom")

        sorry, sorry_build, sorry_log = compile_module("sorryControl", "SorryControl", sources["sorryControl"])
        require(sorry.returncode != 0, "sorry control unexpectedly passed warningAsError")
        require("sorry" in sorry_log.lower(), "sorry control failed for an unexpected reason")
        require(not (sorry_build / "SorryControl.olean").exists(), "sorry control produced olean")

        broken, broken_build, broken_log = compile_module("brokenTarget", "BrokenTarget", sources["brokenTarget"])
        require(broken.returncode != 0, "mutated target hypothesis unexpectedly compiled")
        require(not (broken_build / "BrokenTarget.olean").exists(), "broken target produced olean")

    pin_records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines() if line.startswith("{")]
    require(len(pin_records) == 1 and pin_records[0]["name"] == "weighted_split", "target pin changed or ambiguous")
    require(sha(PIN) == target_inputs["pinCreation"]["pinSha256"], "target pin hash changed")
    report = {
        "schemaVersion": 1,
        "unit": inputs["unit"],
        "purpose": "Falsification and audit controls; counterexamples apply only to weakened/altered statements, never to the original target theorem.",
        "ok": True,
        "sourceCommit": head,
        "targetSourceSha256": sha(target_source),
        "targetPinSha256": sha(PIN),
        "targetInputsSha256": sha(TARGET_INPUTS),
        "inputsSha256": sha(INPUTS),
        "scriptSha256": sha(Path(__file__).resolve()),
        "leanVersion": version.stdout.strip(),
        "packageRevisions": inputs["packageRevisions"],
        "exitCodes": exit_codes,
        "counterexamples": names,
        "counterexampleAxioms": {name: sorted(covered[f"WeightedSplitControls.{name}"]) for name in names},
        "contamination": {"injectedAxiom": "weightedSplitArchiveContamination", "detected": True,
                          "whitelistRejected": True, "detectedAxioms": sorted(detected)},
        "sorryControl": {"strictCompileRejected": True, "oleanProduced": False},
        "brokenTarget": {"singleHypothesisMutation": "hS direction reversed; original positivity proof must fail", "strictCompileRejected": True,
                         "oleanProduced": False},
        "artifactSha256": artifacts,
        "boundaries": [
            "The three valid counterexamples disprove only statements with hS removed, hcoef removed, or the hypothesis coefficient 2 changed to -2.",
            "They are not counterexamples to weighted_split and do not alter its source, pin, or official runs.",
            "Contamination, sorry and broken-target modules are isolated intentional failures and are never imported by target evidence. BrokenTarget reverses hS and tests rejection of the original positivity proof; it is not a counterexample to the mutated statement.",
            "No Nanoda replay, RH proof, empirical validation, or external third-party review is claimed.",
        ],
    }
    (out / "reproduction.json").write_text(
        json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("NEGATIVE_CONTROLS_OK", inputs["unit"])
    print("OUTPUT", out)
    print("REPORT_SHA256", sha(out / "reproduction.json"))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        print(f"NEGATIVE_CONTROLS_FAILED {error}", file=sys.stderr)
        sys.exit(1)
