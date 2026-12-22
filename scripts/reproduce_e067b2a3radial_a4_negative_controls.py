#!/usr/bin/env python3
"""Fresh fail-closed Lean controls for E067B2A3Radial.a4 / a4-d8afd8733f.

Five construction checks import and evaluate the pinned original definition.
They are not counterexamples to a definition. A separate altered-statement
check distinguishes a4 from the expression without its final division by two.
Isolated modules verify injected-axiom detection, strict sorry rejection, and
strict rejection of a self-referential mutation of the target definition.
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
EVIDENCE = ROOT / "data/proof-atlas/evidence/a4_radial_d8afd8733f_0bf3722"
CONTROLS = EVIDENCE / "negative-controls"
INPUTS = CONTROLS / "reproduction-inputs.json"
TARGET_INPUTS = EVIDENCE / "reproduction-inputs.json"
PIN = ROOT / "data/proof-atlas/kernel-exports/e067b2a3radial_a4.jsonl"
MODULE = "E067B2A3Radial"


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
    require(inputs["unit"] == "a4-d8afd8733f", "wrong controls unit")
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
    old = "noncomputable def a4 (f h φ : ℝ → ℝ) (r : ℝ) : ℝ := F φ r * q f h r / 2"
    new = "noncomputable def a4 (f h φ : ℝ → ℝ) (r : ℝ) : ℝ := a4 f h φ r * q f h r / 2"
    require(original.count(old) == 1, "target definition mutation anchor is not unique")
    require(sources["brokenTarget"].read_text(encoding="utf-8") == original.replace(old, new),
            "broken target is not exactly the self-referential definition mutation")
    construction_text = sources["counterexamples"].read_text(encoding="utf-8")
    require(construction_text.count(f"import {MODULE}") == 1,
            "construction checks must import the pinned target module exactly once")
    for name in ("contamination", "sorryControl", "brokenTarget"):
        text = sources[name].read_text(encoding="utf-8")
        require(f"import {MODULE}" not in text and "a4-d8afd8733f" not in text,
                f"isolated control imports or references target unit: {name}")

    names = inputs["controls"]["expectedConstructionCheckNames"]
    probe_text = "import Counterexamples\n" + "".join(
        f"#print axioms RadialA4Controls.{name}\n" for name in names)
    (out / "ConstructionAxiomProbe.lean").write_text(probe_text, encoding="utf-8")
    contamination_probe = "import Contamination\n#print axioms radialA4Contaminated\n"
    (out / "ContaminationAxiomProbe.lean").write_text(contamination_probe, encoding="utf-8")

    artifacts: dict[str, str] = {}
    exit_codes: dict[str, int] = {}
    with tempfile.TemporaryDirectory(prefix="radial-a4-controls-") as temporary:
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
            if key == "counterexamples":
                # Build the unchanged pinned target first so the construction
                # checks import its actual olean, never a copied definition.
                shutil.copyfile(target_source, build / f"{MODULE}.lean")
                target_compiled = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o",
                                       f"{MODULE}.olean", f"{MODULE}.lean"], build, environment(build))
                target_log = (f"=== {MODULE} for construction controls ===\nexitCode={target_compiled.returncode}\n"
                              + public_text(target_compiled.stdout + target_compiled.stderr, build))
                (out / "target-for-controls-compile.log").write_text(target_log, encoding="utf-8")
                artifacts["targetForControlsCompileLog"] = sha(out / "target-for-controls-compile.log")
                artifacts["targetForControlsOlean"] = sha(build / f"{MODULE}.olean") if (build / f"{MODULE}.olean").is_file() else ""
                exit_codes["targetForControls"] = target_compiled.returncode
                require(target_compiled.returncode == 0, "pinned target did not compile for construction controls")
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
        require(compiled.returncode == 0, "construction checks did not compile")
        require((build / "Counterexamples.olean").is_file(), "construction-check olean missing")
        artifacts["counterexamplesOlean"] = sha(build / "Counterexamples.olean")
        shutil.copyfile(out / "ConstructionAxiomProbe.lean", build / "ConstructionAxiomProbe.lean")
        probed = run([str(LEAN), "ConstructionAxiomProbe.lean"], build, environment(build))
        probe_log = public_text(probed.stdout + probed.stderr, build)
        (out / "construction-axiom-probe.log").write_text(probe_log, encoding="utf-8")
        artifacts["constructionAxiomProbeLog"] = sha(out / "construction-axiom-probe.log")
        artifacts["constructionProbeSource"] = sha(out / "ConstructionAxiomProbe.lean")
        exit_codes["constructionProbe"] = probed.returncode
        require(probed.returncode == 0, "construction axiom probe failed")
        lines = [line for line in probe_log.splitlines() if "depends on axioms" in line]
        require(len(lines) == len(names), "incomplete construction-check axiom coverage")
        require("sorryAx" not in probe_log, "sorryAx in construction-check probe")
        allowed = set(inputs["controls"]["allowedAxioms"])
        covered: dict[str, set[str]] = {}
        for line in lines:
            match = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
            require(match is not None, "unparseable construction-check axiom line")
            covered[match.group(1)] = {x.strip() for x in match.group(2).split(",") if x.strip()}
        for name in names:
            full = f"RadialA4Controls.{name}"
            require(full in covered, f"missing construction-check axiom line: {full}")
            require(covered[full] <= allowed, f"non-whitelisted construction-check axiom: {full}")

        contaminated, _, contamination_log = compile_module("contamination", "Contamination", sources["contamination"])
        require(contaminated.returncode == 0, "isolated contamination module should compile so the audit can reject it")
        require("radialA4ArchiveContamination" in contamination_log,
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
        require("radialA4Contaminated" in contamination_probe_log
                and "radialA4ArchiveContamination" in contamination_probe_log,
                "contamination probe did not detect injected axiom")
        detected = {x.strip() for x in re.search(r"depends on axioms: \[([^\]]*)\]", contamination_probe_log).group(1).split(",")}
        require(not detected <= allowed, "audit whitelist failed to reject injected axiom")

        sorry, sorry_build, sorry_log = compile_module("sorryControl", "SorryControl", sources["sorryControl"])
        require(sorry.returncode != 0, "sorry control unexpectedly passed warningAsError")
        require("sorry" in sorry_log.lower(), "sorry control failed for an unexpected reason")
        require(not (sorry_build / "SorryControl.olean").exists(), "sorry control produced olean")

        broken, broken_build, broken_log = compile_module("brokenTarget", "BrokenTarget", sources["brokenTarget"])
        require(broken.returncode != 0, "self-referential target mutation unexpectedly compiled")
        require(not (broken_build / "BrokenTarget.olean").exists(), "broken target produced olean")

    pin_records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines() if line.startswith("{")]
    require(len(pin_records) == 1 and pin_records[0]["name"] == "E067B2A3Radial.a4", "target pin changed or ambiguous")
    require(sha(PIN) == target_inputs["pinCreation"]["pinSha256"], "target pin hash changed")
    report = {
        "schemaVersion": 1,
        "unit": inputs["unit"],
        "purpose": "Construction and audit controls for a noncomputable definition; no counterexample to the definition is claimed.",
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
        "constructionChecks": names,
        "constructionCheckAxioms": {name: sorted(covered[f"RadialA4Controls.{name}"]) for name in names},
        "alteredStatementChecks": ["altered_without_div_two_distinct"],
        "contamination": {"injectedAxiom": "radialA4ArchiveContamination", "detected": True,
                          "whitelistRejected": True, "detectedAxioms": sorted(detected)},
        "sorryControl": {"strictCompileRejected": True, "oleanProduced": False},
        "brokenTarget": {"selfReferentialDefinitionMutation": "F φ r -> a4 f h φ r",
                         "strictCompileRejected": True, "oleanProduced": False},
        "artifactSha256": artifacts,
        "boundaries": [
            "The five checks evaluate or distinguish the actual imported definition; they are constructionChecks, not counterexamples to a definition.",
            "altered_without_div_two_distinct applies only to the altered expression without the final division by two and does not alter the target source, pin, or official runs.",
            "The negative-radicand check documents Lean's total Real.sqrt convention (sqrt x = 0 for x ≤ 0), not a physical domain validation.",
            "Contamination, sorry and broken-target modules are isolated intentional failures and are never imported by target evidence. BrokenTarget tests strict rejection of a self-referential definition mutation.",
            "No Nanoda replay, RH proof, M1/T09 closure, SSZ validation, physical clock selection, empirical validation, or external third-party review is claimed.",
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
