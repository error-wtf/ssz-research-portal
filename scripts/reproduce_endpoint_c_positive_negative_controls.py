#!/usr/bin/env python3
"""Two fresh official runs for endpoint_C_positive's independent Lean controls.

The controls import Mathlib only and never import or reference the target
theorem or its sibling. Each invocation compiles NegativeControls.lean in a
fresh directory and probes every expected control theorem for axioms.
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
CONTROLS = ROOT / "data/proof-atlas/evidence/endpoint_c_positive_132b188d_0bf3722/negative-controls"
INPUTS = CONTROLS / "reproduction-inputs.json"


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
    require(inputs["unit"] == "endpoint_c_positive-1552b4abf4", "wrong controls unit")
    require(LEAN.is_file(), "pinned Lean binary missing")
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    require(head == inputs["sourceCommit"], "source HEAD moved")
    source = CONTROLS / "NegativeControls.lean"
    require(sha(source) == inputs["controls"]["sha256"], "controls source hash mismatch")
    source_text = source.read_text(encoding="utf-8")
    require("import Mathlib" in source_text and "import EndpointBounds" not in source_text,
            "controls must import Mathlib only")
    for forbidden in ("endpoint_C_positive", "exp_bound_small", "Real.exp", "Real.log"):
        require(forbidden not in source_text, f"forbidden target/sibling reference: {forbidden}")
    require(not re.search(r"\bsorry\b", re.sub(r"/-.*?-/|--[^\n]*", "", source_text, flags=re.S)),
            "sorry token in controls")
    names = re.findall(r"^theorem\s+(control_[\w']+)", source_text, re.M)
    require(names == inputs["controls"]["expectedExamples"], "control theorem inventory/order mismatch")
    require(len(names) == 15 and len(set(names)) == 15, "expected 15 unique controls")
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
    probe_text = "import NegativeControls\n" + "".join(
        f"#print axioms EndpointControls.{name}\n" for name in names)
    (out / "AxiomProbe.lean").write_text(probe_text, encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="endpoint-c-controls-") as temporary:
        build = Path(temporary)
        shutil.copyfile(source, build / "NegativeControls.lean")
        shutil.copyfile(out / "AxiomProbe.lean", build / "AxiomProbe.lean")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *caches]))
        env["LEAN_SYSROOT"] = str(LEAN.parent.parent)
        env["PATH"] = str(LEAN.parent) + os.pathsep + env.get("PATH", "")
        compiled = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o",
                        "NegativeControls.olean", "NegativeControls.lean"], build, env)
        compile_log = ("=== NegativeControls ===\nexitCode=" + str(compiled.returncode) + "\n"
                       + public_text(compiled.stdout + compiled.stderr, build))
        require(compiled.returncode == 0, "controls compile failed; see compile.log")
        compile_log += "ENDE 0\n"
        (out / "compile.log").write_text(compile_log, encoding="utf-8")
        probed = run([str(LEAN), "AxiomProbe.lean"], build, env)
        probe_log = public_text(probed.stdout + probed.stderr, build)
        (out / "axiom-probe.log").write_text(probe_log, encoding="utf-8")
        require(probed.returncode == 0, "controls axiom probe failed")
        lines = [line for line in probe_log.splitlines() if "depends on axioms" in line]
        require(len(lines) == len(names), "incomplete controls axiom coverage")
        require("sorryAx" not in probe_log, "sorryAx in controls probe")
        allowed = set(inputs["controls"]["allowedAxioms"])
        covered: dict[str, set[str]] = {}
        for line in lines:
            match = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
            require(match is not None, "unparseable controls axiom line")
            covered[match.group(1)] = {x.strip() for x in match.group(2).split(",") if x.strip()}
        for name in names:
            full = f"EndpointControls.{name}"
            require(full in covered, f"missing control axiom line: {full}")
            require(covered[full] <= allowed, f"non-whitelisted control axiom: {full}")
        olean = build / "NegativeControls.olean"
        require(olean.is_file(), "controls olean missing")
        report = {
            "schemaVersion": 1,
            "unit": inputs["unit"],
            "purpose": "independent actual Lean controls; no target theorem or sibling reference",
            "ok": True,
            "noSorryAx": True,
            "sourceCommit": head,
            "controlsSha256": sha(source),
            "inputsSha256": sha(INPUTS),
            "scriptSha256": sha(Path(__file__).resolve()),
            "leanVersion": version.stdout.strip(),
            "packageRevisions": inputs["packageRevisions"],
            "exitCodes": {"compile": compiled.returncode, "axiomProbe": probed.returncode},
            "examples": names,
            "axiomProbe": {"coveredCount": len(covered), "noSorryAx": True,
                           "allowedAxioms": sorted(allowed)},
            "artifactSha256": {"compileLog": sha(out / "compile.log"),
                               "axiomProbeLog": sha(out / "axiom-probe.log"),
                               "probeSource": sha(out / "AxiomProbe.lean"),
                               "controlsSource": sha(source),
                               "controlsOlean": sha(olean)},
            "boundaries": [
                "Controls are separate evidence and do not alter the target kernel pin or fixed inputs.",
                "No RH proof, empirical validation, Nanoda replay or external third-party review is claimed.",
                "Two independent invocations must be compared externally using the frozen control inputs.",
            ],
        }
        (out / "reproduction.json").write_text(
            json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("CONTROLS_REPRODUCTION_OK", len(names), inputs["unit"])
    print("OUTPUT", out)
    print("REPORT_SHA256", sha(out / "reproduction.json"))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        print(f"CONTROLS_REPRODUCTION_FAILED {error}", file=sys.stderr)
        sys.exit(1)
