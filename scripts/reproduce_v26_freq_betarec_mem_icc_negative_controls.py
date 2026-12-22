#!/usr/bin/env python3
"""Fresh Lean negative-control reproduction for betarec_mem_icc-372d6da640.

Compiles the pinned target, its direct dependency and NegativeControls.lean in a
fresh temporary directory. The control file contains actual Lean examples and
#print axioms commands; no semantic result is hardcoded in this runner.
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
REPO = ROOT.parent / "beweise-repo"
PACKAGES = ROOT.parent / "math-verify" / ".lake" / "packages"
LEAN = ROOT.parent / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0-rc4" / "bin" / "lean"
EVIDENCE = ROOT / "data/proof-atlas/evidence/v26_freq_betarec_mem_icc_b64ceaa0_0bf3722/negative-controls"
INPUTS = EVIDENCE / "reproduction-inputs.json"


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
    require(inputs["unit"] == "betarec_mem_icc-372d6da640", "wrong fixed-input unit")
    require(inputs["purpose"] == "actual Lean negative controls, separate from target pin runs",
            "wrong fixed-input purpose")
    require(LEAN.is_file(), "pinned Lean binary missing")
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    require(head == inputs["sourceCommit"], "source HEAD moved")
    target_rel = inputs["sources"]["target"]["path"]
    dependency_rel = inputs["sources"]["directDependency"]["path"]
    target_source = REPO / target_rel
    dependency_source = REPO / dependency_rel
    controls_source = ROOT / inputs["controls"]["path"]
    require(sha(target_source) == inputs["sources"]["target"]["sha256"], "target source hash mismatch")
    require(sha(dependency_source) == inputs["sources"]["directDependency"]["sha256"],
            "dependency source hash mismatch")
    require(sha(controls_source) == inputs["controls"]["sha256"], "controls source hash mismatch")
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

    with tempfile.TemporaryDirectory(prefix="v26-freq-betarec-mem-icc-controls-") as temporary:
        build = Path(temporary)
        shutil.copyfile(dependency_source, build / "DiscreteSagnacTicks.lean")
        shutil.copyfile(target_source, build / "DynamicReciprocalFrequencyReconstruction.lean")
        shutil.copyfile(controls_source, build / "NegativeControls.lean")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *caches]))
        env["LEAN_SYSROOT"] = str(LEAN.parent.parent)
        env["PATH"] = str(LEAN.parent) + os.pathsep + env.get("PATH", "")

        dependency = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o",
                          "DiscreteSagnacTicks.olean", "DiscreteSagnacTicks.lean"], build, env)
        target = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o",
                      "DynamicReciprocalFrequencyReconstruction.olean",
                      "DynamicReciprocalFrequencyReconstruction.lean"], build, env)
        controls = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o",
                        "NegativeControls.olean", "NegativeControls.lean"], build, env)
        compile_log = (
            "=== DiscreteSagnacTicks ===\nexitCode=" + str(dependency.returncode) + "\n"
            + public_text(dependency.stdout + dependency.stderr, build)
            + "=== DynamicReciprocalFrequencyReconstruction ===\nexitCode=" + str(target.returncode) + "\n"
            + public_text(target.stdout + target.stderr, build)
            + "=== NegativeControls ===\nexitCode=" + str(controls.returncode) + "\n"
            + public_text(controls.stdout + controls.stderr, build)
        )
        (out / "compile.log").write_text(compile_log, encoding="utf-8")
        require(dependency.returncode == 0 and target.returncode == 0 and controls.returncode == 0,
                "negative-control compile failed; see compile.log")
        (out / "compile.log").write_text(compile_log + "ENDE 0\n", encoding="utf-8")

        log = (out / "compile.log").read_text(encoding="utf-8")
        require("sorryAx" not in log, "sorryAx in negative controls")
        axiom_lines = []
        current = None
        for line in log.splitlines():
            if line.startswith("'"):
                if current is not None:
                    axiom_lines.append(current)
                current = line
            elif current is not None and line[:1].isspace():
                current += " " + line.strip()
        if current is not None:
            axiom_lines.append(current)
        axiom_lines = [re.sub(r",\s+", ", ", line) for line in axiom_lines]
        examples = inputs["controls"]["expectedExamples"]
        require(len(axiom_lines) == len(examples),
                f"expected {len(examples)} axiom lines, got {len(axiom_lines)}")
        allowed = set(inputs["controls"]["allowedAxioms"])
        for name, line in zip(examples, axiom_lines):
            require(name in line, f"missing or out-of-order axiom line for {name}: {line}")
            match = re.search(r"depends on axioms: \[([^\]]*)\]", line)
            if match:
                used = {item.strip() for item in match.group(1).split(",") if item.strip()}
                require(used <= allowed, f"non-whitelisted axiom for {name}: {used}")
            else:
                require("does not depend on any axioms" in line, f"unparseable axiom line: {line}")

        dependency_olean = build / "DiscreteSagnacTicks.olean"
        target_olean = build / "DynamicReciprocalFrequencyReconstruction.olean"
        controls_olean = build / "NegativeControls.olean"
        require(all(path.is_file() for path in (dependency_olean, target_olean, controls_olean)),
                "olean output missing")
        report = {
            "schemaVersion": 1,
            "unit": inputs["unit"],
            "purpose": inputs["purpose"],
            "ok": True,
            "noSorryAx": True,
            "sourceCommit": head,
            "sourceSha256": sha(target_source),
            "directDependencySha256": sha(dependency_source),
            "controlsSha256": sha(controls_source),
            "inputsSha256": sha(INPUTS),
            "scriptSha256": sha(Path(__file__).resolve()),
            "leanVersion": version.stdout.strip(),
            "packageRevisions": inputs["packageRevisions"],
            "exitCodes": {
                "directDependencyCompile": dependency.returncode,
                "targetCompile": target.returncode,
                "negativeControlsCompile": controls.returncode,
            },
            "examples": examples,
            "axiomProbe": {
                "coveredCount": len(axiom_lines),
                "allowedAxioms": sorted(allowed),
                "noSorryAx": True,
            },
            "artifactSha256": {
                "compileLog": sha(out / "compile.log"),
                "controlsSource": sha(controls_source),
                "dependencyOlean": sha(dependency_olean),
                "targetOlean": sha(target_olean),
                "controlsOlean": sha(controls_olean),
            },
            "boundaries": [
                "Negative controls are separate evidence and do not alter the target kernel pin or its fixed inputs.",
                "No physical clock selection, empirical validation, Nanoda replay or external third-party review is claimed.",
                "Two independent invocations must be compared externally using the fixed control inputs.",
            ],
        }
        (out / "reproduction.json").write_text(
            json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print("NEGATIVE_CONTROLS_OK", inputs["unit"])
    print("OUTPUT", out)
    print("REPORT_SHA256", sha(out / "reproduction.json"))
    print("EXAMPLES", len(examples))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        print(f"NEGATIVE_CONTROLS_FAILED {error}", file=sys.stderr)
        sys.exit(1)
