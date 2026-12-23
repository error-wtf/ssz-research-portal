#!/usr/bin/env python3
"""Fail-closed construction and negative controls for laguerre_limit.

The construction module imports a freshly compiled XiPhase. It checks actual
reapplication, limit uniqueness against the true derivative, and an independent
limit derivation with an inlined product rule that uses neither the target
nor its predecessor laguerre_boundary nor the P_derivative shortcut. Isolated controls require strict rejection of
sorry and of the sign-mutated target, and detection/whitelist rejection of an
injected axiom. Two official invocations must be byte-identical.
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
REPLAY = ROOT.parent / ".local" / "share" / "beweise-main-full-20261221"
LEAN = ROOT.parent / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0-rc4" / "bin" / "lean"
EVIDENCE = ROOT / "data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722"
CONTROLS = EVIDENCE / "negative-controls"
INPUTS = CONTROLS / "reproduction-inputs.json"
TARGET_INPUTS = EVIDENCE / "reproduction-inputs.json"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_laguerre_limit.jsonl"
FRESH_MODULES = ("XiCenter", "XiTransverse", "XiPhase")
NAMESPACE = "XiLaguerreLimitControls"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def run(command: list[str], cwd: Path, env: dict[str, str]) -> subprocess.CompletedProcess:
    return subprocess.run(command, cwd=cwd, env=env, text=True, capture_output=True, check=False, timeout=600)


def public_text(text: str, build: Path) -> str:
    for path, replacement in ((str(build), "<build>"), (str(REPO), "<repo>"),
                              (str(REPLAY), "<replay>"), (str(ROOT), "<portal>"),
                              (str(ROOT.parent), "<workspace>")):
        text = text.replace(path, replacement)
    text = re.sub(r"/[t]mp/[^\s:]+", "<tmp>", text)
    require(not re.search(r"/[h]ome/|/[t]mp/|/[r]oot/", text), "private path remained in public log")
    require("\u00ad" not in text and not re.search(r"[\u0400-\u04FF]|[\u3000-\u9FFF\uAC00-\uD7AF]", text),
            "problematic character in public log")
    return text


def axiom_lines(log: str) -> dict[str, set[str]]:
    # Lean wraps long axiom lists across multiple lines; parse with DOTALL so
    # both single-line and wrapped renderings are accepted, and fail closed if
    # any "depends on axioms" occurrence does not parse exactly once.
    covered: dict[str, set[str]] = {}
    matches = list(re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.S))
    require(len(matches) == log.count("depends on axioms"), "unparseable axiom line")
    for match in matches:
        name = match.group(1)
        require(name not in covered, "duplicate axiom line")
        covered[name] = {x for x in re.split(r"[,\s]+", match.group(2)) if x}
    return covered


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    out = ROOT / args.out
    require(not out.exists(), "output directory already exists; fresh directory required")
    out.mkdir(parents=True)
    inputs = json.loads(INPUTS.read_text(encoding="utf-8"))
    target_inputs = json.loads(TARGET_INPUTS.read_text(encoding="utf-8"))
    require(inputs["unit"] == "laguerre_limit-c24fe88703", "wrong controls unit")
    require(target_inputs["status"] == "OFFICIAL_FROZEN_AFTER_PRELIMINARY", "target inputs not frozen")
    require(sha(Path(__file__).resolve()) == inputs["scriptSha256"], "controls script hash mismatch")
    require(sha(TARGET_INPUTS) == inputs["targetInputsSha256"], "target fixed inputs changed")
    official_report_path = EVIDENCE / "official-run1/reproduction.json"
    require(sha(official_report_path) == inputs["officialTargetReportSha256"], "official target report changed")
    official_report = json.loads(official_report_path.read_text(encoding="utf-8"))
    require(official_report["ok"] and official_report["recordEqualsPin"] and official_report["noSorryAx"], "official target report not green")
    require(LEAN.is_file() and REPLAY.is_dir(), "pinned toolchain/cache missing")
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    require(head == inputs["sourceCommit"] == target_inputs["sourceCommit"], "source HEAD moved")
    version = run([str(LEAN), "--version"], ROOT, os.environ.copy())
    require(version.returncode == 0 and inputs["toolchain"]["leanVersion"] in version.stdout, "Lean version mismatch")
    require(sha(REPLAY / "quittung.json") == target_inputs["replayCache"]["quittungSha256"], "replay receipt changed")

    caches: list[Path] = [REPLAY / "bau"]
    for name, revision in inputs["packageRevisions"].items():
        package = (PACKAGES / name).resolve()
        require(package.is_dir(), f"package missing: {name}")
        actual = subprocess.check_output(["git", "-c", f"safe.directory={package}", "-C", str(package), "rev-parse", "HEAD"], text=True).strip()
        require(actual == revision, f"package revision mismatch: {name}")
        cache = package / ".lake" / "build" / "lib" / "lean"
        if cache.is_dir() and any(cache.rglob("*.olean")):
            caches.append(cache)
    require(any((cache / "Mathlib.olean").is_file() for cache in caches), "Mathlib cache missing")

    sources: dict[str, Path] = {}
    for name, fixed in inputs["sources"].items():
        path = CONTROLS / fixed["file"]
        require(sha(path) == fixed["sha256"], f"control source hash mismatch: {name}")
        sources[name] = path
    fresh_sources = {name: REPO / target_inputs["sources"][name]["path"] for name in FRESH_MODULES}
    for name, path in fresh_sources.items():
        require(sha(path) == target_inputs["sources"][name]["sha256"], f"fresh target source changed: {name}")
    original = fresh_sources["XiPhase"].read_text(encoding="utf-8")
    old = "      (𝓝 (deriv A t ^ 2 - A t * deriv (deriv A) t)) := by"
    new = "      (𝓝 (deriv A t ^ 2 + A t * deriv (deriv A) t)) := by"
    require(original.count(old) == 1, "sign mutation anchor not unique")
    require(sources["brokenTarget"].read_text(encoding="utf-8") == original.replace(old, new),
            "broken target is not exactly the one-sign mutation")
    construction = sources["construction"].read_text(encoding="utf-8")
    require(construction.count("import XiPhase") == 1, "construction must import actual XiPhase once")
    independent = construction.split("theorem independent_chain_no_target", 1)[1].split("end XiLaguerreLimitControls", 1)[0]
    require("laguerre_limit" not in independent and "laguerre_boundary" not in independent
            and "P_derivative" not in independent,
            "independent chain control references target, predecessor or P_derivative shortcut")
    for name in ("brokenTarget", "sorryControl", "contamination"):
        text = sources[name].read_text(encoding="utf-8")
        require("import XiPhase" not in text and "import ConstructionChecks" not in text,
                f"isolated control imports target/construction: {name}")

    names = inputs["controls"]["expectedConstructionCheckNames"]
    probe_text = "import ConstructionChecks\n" + "".join(f"#print axioms {NAMESPACE}.{name}\n" for name in names)
    (out / "ConstructionAxiomProbe.lean").write_text(probe_text, encoding="utf-8")
    contamination_probe = "import Contamination\n#print axioms laguerreLimitContaminated\n"
    (out / "ContaminationAxiomProbe.lean").write_text(contamination_probe, encoding="utf-8")
    artifacts: dict[str, str] = {}
    exit_codes: dict[str, int] = {}

    with tempfile.TemporaryDirectory(prefix="xi-laguerre-limit-controls-") as temporary:
        temp = Path(temporary)

        def environment(build: Path) -> dict[str, str]:
            env = os.environ.copy()
            env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *caches]))
            env["LEAN_SYSROOT"] = str(LEAN.parent.parent)
            env["PATH"] = str(LEAN.parent) + os.pathsep + env.get("PATH", "")
            return env

        def compile_isolated(key: str, module: str, source: Path) -> tuple[subprocess.CompletedProcess, Path, str]:
            build = temp / key
            build.mkdir()
            shutil.copyfile(source, build / f"{module}.lean")
            compiled = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o", f"{module}.olean", f"{module}.lean"], build, environment(build))
            log = f"=== {module} ===\nexitCode={compiled.returncode}\n" + public_text(compiled.stdout + compiled.stderr, build)
            (out / f"{key}-compile.log").write_text(log, encoding="utf-8")
            artifacts[f"{key}CompileLog"] = sha(out / f"{key}-compile.log")
            artifacts[f"{key}Source"] = sha(source)
            exit_codes[key] = compiled.returncode
            return compiled, build, log

        # Construction checks use newly compiled target modules, not the
        # cached XiPhase olean. The build directory precedes every cache.
        build = temp / "construction"
        build.mkdir()
        target_log_parts = []
        fresh_rows = []
        for name in FRESH_MODULES:
            shutil.copyfile(fresh_sources[name], build / f"{name}.lean")
            compiled = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"], build, environment(build))
            exit_codes[f"target{name}"] = compiled.returncode
            target_log_parts.append(f"=== fresh {name} for construction controls ===\nexitCode={compiled.returncode}\n" + public_text(compiled.stdout + compiled.stderr, build))
            require(compiled.returncode == 0 and (build / f"{name}.olean").is_file(), f"fresh target compile failed: {name}")
            fresh_rows.append({"module": name, "oleanSha256": sha(build / f"{name}.olean")})
        (out / "target-for-controls-compile.log").write_text("\n".join(target_log_parts) + "\nENDE 0\n", encoding="utf-8")
        artifacts["targetForControlsCompileLog"] = sha(out / "target-for-controls-compile.log")
        expected_oleans = inputs["controls"]["expectedFreshTargetOleans"]
        require({r["module"]: r["oleanSha256"] for r in fresh_rows} == expected_oleans, "fresh target olean differs from official target run")
        artifacts["targetForControlsOleans"] = json.dumps(fresh_rows, sort_keys=True)

        shutil.copyfile(sources["construction"], build / "ConstructionChecks.lean")
        constructed = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o", "ConstructionChecks.olean", "ConstructionChecks.lean"], build, environment(build))
        construction_log = "=== ConstructionChecks ===\nexitCode=" + str(constructed.returncode) + "\n" + public_text(constructed.stdout + constructed.stderr, build)
        (out / "construction-compile.log").write_text(construction_log, encoding="utf-8")
        artifacts["constructionCompileLog"] = sha(out / "construction-compile.log")
        artifacts["constructionSource"] = sha(sources["construction"])
        exit_codes["construction"] = constructed.returncode
        require(constructed.returncode == 0 and (build / "ConstructionChecks.olean").is_file(), "construction checks failed")
        artifacts["constructionOlean"] = sha(build / "ConstructionChecks.olean")
        shutil.copyfile(out / "ConstructionAxiomProbe.lean", build / "ConstructionAxiomProbe.lean")
        probed = run([str(LEAN), "-DwarningAsError=true", "ConstructionAxiomProbe.lean"], build, environment(build))
        probe_log = public_text(probed.stdout + probed.stderr, build)
        (out / "construction-axiom-probe.log").write_text(probe_log, encoding="utf-8")
        artifacts["constructionAxiomProbeLog"] = sha(out / "construction-axiom-probe.log")
        artifacts["constructionProbeSource"] = sha(out / "ConstructionAxiomProbe.lean")
        exit_codes["constructionProbe"] = probed.returncode
        require(probed.returncode == 0 and "sorryAx" not in probe_log, "construction axiom probe failed")
        covered = axiom_lines(probe_log)
        allowed = set(inputs["controls"]["allowedAxioms"])
        expected_axioms = inputs["controls"]["expectedConstructionCheckAxioms"]
        require(len(covered) == len(names), "incomplete construction axiom coverage")
        for name in names:
            full = f"{NAMESPACE}.{name}"
            require(full in covered, f"missing construction axiom line: {full}")
            require(covered[full] == set(expected_axioms[name]) and covered[full] <= allowed,
                    f"unexpected construction axioms: {full}")

        contaminated, contamination_build, contamination_log = compile_isolated("contamination", "Contamination", sources["contamination"])
        require(contaminated.returncode == 0, "contamination module should compile for audit detection")
        require("laguerreLimitArchiveContamination" in contamination_log, "injected axiom absent from compile log")
        shutil.copyfile(out / "ContaminationAxiomProbe.lean", contamination_build / "ContaminationAxiomProbe.lean")
        contamination_probed = run([str(LEAN), "ContaminationAxiomProbe.lean"], contamination_build, environment(contamination_build))
        contamination_probe_log = public_text(contamination_probed.stdout + contamination_probed.stderr, contamination_build)
        (out / "contamination-axiom-probe.log").write_text(contamination_probe_log, encoding="utf-8")
        artifacts["contaminationAxiomProbeLog"] = sha(out / "contamination-axiom-probe.log")
        artifacts["contaminationProbeSource"] = sha(out / "ContaminationAxiomProbe.lean")
        exit_codes["contaminationProbe"] = contamination_probed.returncode
        require(contamination_probed.returncode == 0, "contamination probe execution failed")
        detected_covered = axiom_lines(contamination_probe_log)
        require("laguerreLimitContaminated" in detected_covered, "contamination probe did not detect target")
        detected = detected_covered["laguerreLimitContaminated"]
        require("laguerreLimitArchiveContamination" in detected and not detected <= allowed,
                "audit whitelist failed to reject injected axiom")

        sorry, sorry_build, sorry_log = compile_isolated("sorryControl", "SorryControl", sources["sorryControl"])
        require(sorry.returncode != 0 and "sorry" in sorry_log.lower(), "sorry control did not fail for sorry")
        require(not (sorry_build / "SorryControl.olean").exists(), "sorry control produced olean")
        broken, broken_build, broken_log = compile_isolated("brokenTarget", "BrokenTarget", sources["brokenTarget"])
        require(broken.returncode != 0, "sign-mutated target unexpectedly compiled")
        require("laguerre_limit" in broken_log, "broken target log does not identify the target")
        for substring in inputs["controls"]["brokenTargetRequiredLogSubstrings"]:
            require(substring in broken_log, f"broken target log missing expected evidence: {substring}")
        require(not (broken_build / "BrokenTarget.olean").exists(), "broken target produced olean")

    pin_records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines() if line.startswith("{")]
    require(len(pin_records) == 1 and pin_records[0]["name"] == "RHPhaseParity.laguerre_limit", "target pin changed")
    report = {
        "schemaVersion": 1, "unit": inputs["unit"], "ok": True, "sourceCommit": head,
        "targetSourceSha256": sha(fresh_sources["XiPhase"]), "targetPinSha256": sha(PIN),
        "targetInputsSha256": sha(TARGET_INPUTS), "officialTargetReportSha256": sha(official_report_path),
        "inputsSha256": sha(INPUTS), "scriptSha256": sha(Path(__file__).resolve()),
        "leanVersion": version.stdout.strip(), "packageRevisions": inputs["packageRevisions"],
        "exitCodes": exit_codes, "freshTargetForControls": fresh_rows,
        "constructionChecks": names,
        "constructionCheckAxioms": {name: sorted(covered[f"{NAMESPACE}.{name}"]) for name in names},
        "independentChainUsesTarget": False,
        "contamination": {"injectedAxiom": "laguerreLimitArchiveContamination", "detected": True,
                          "whitelistRejected": True, "detectedAxioms": sorted(detected)},
        "sorryControl": {"strictCompileRejected": True, "oleanProduced": False},
        "brokenTarget": {"mutation": "change minus before the A*deriv(deriv A) term to plus in the laguerre_limit conclusion (𝓝-wrapped line)",
                         "strictCompileRejected": True, "oleanProduced": False},
        "artifactSha256": artifacts,
        "boundaries": [
            "Construction checks import freshly compiled XiCenter/XiTransverse/XiPhase; the cached XiPhase olean is not used for these checks.",
            "target_reapplication and target_limit_unique use the actual target; independent_chain_no_target proves the same limit statement with an inlined product rule plus tendsto_slope_zero, referencing neither laguerre_limit, laguerre_boundary nor P_derivative.",
            "BrokenTarget is exactly the original XiPhase source with only the sign before the A*deriv(deriv A) term in the laguerre_limit conclusion mutated; its strict failure supports necessity of that sign in this proof, not an RH or Laguerre-inequality conclusion.",
            "Contamination and SorryControl are isolated intentional audit modules and are never imported by target evidence.",
            "No new Nanoda replay, RH proof, sign-gate closure, M1/T09/SSZ result, empirical validation or external third-party review is claimed.",
        ],
    }
    (out / "reproduction.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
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
