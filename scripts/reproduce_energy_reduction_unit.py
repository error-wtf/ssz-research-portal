#!/usr/bin/env python3
"""Fresh Lean reproduction for energy_reduction-1aed8cb6e3.

One invocation compiles EnergyReduction in a fresh temporary directory, exports
kernel data with trustLevel 0 and runs a target-first axiom probe for both
module theorems. A preliminary --allow-missing-pin invocation only creates the
pin and is not official evidence. Official run1/run2 use frozen exact inputs
and must produce byte-identical text artifacts and identical olean hashes.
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
EVIDENCE = ROOT / "data/proof-atlas/evidence/energy_reduction_1aed8cb6e3_0bf3722"
INPUTS = EVIDENCE / "reproduction-inputs.json"
PIN = ROOT / "data/proof-atlas/kernel-exports/energy_reduction.jsonl"
TARGET_NAME = "energy_reduction"
MODULE = "EnergyReduction"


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


def theorem_names(source: str) -> list[str]:
    clean = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
    require(not re.search(r"\bsorry\b", clean), "sorry token in target source")
    names = re.findall(
        r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+([^\s:({\[\]]+)",
        clean, flags=re.M)
    require(len(names) == 2 and len(set(names)) == 2, "theorem/lemma inventory mismatch")
    require(TARGET_NAME in names and "weighted_split" in names, "module theorem inventory mismatch")
    return [TARGET_NAME, *[name for name in names if name != TARGET_NAME]]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, help="new output directory relative to portal root")
    parser.add_argument("--allow-missing-pin", action="store_true",
                        help="preliminary pin-creation run only; recordEqualsPin=false and not official evidence")
    args = parser.parse_args()
    out = ROOT / args.out
    require(not out.exists(), "output directory already exists; fresh directory required")
    out.mkdir(parents=True)

    inputs = json.loads(INPUTS.read_text(encoding="utf-8"))
    require(inputs["unit"] == "energy_reduction-1aed8cb6e3", "wrong fixed-input unit")
    require(inputs["declaration"] == TARGET_NAME, "wrong fixed-input declaration")
    require(sha(Path(__file__).resolve()) == inputs["scriptSha256"], "reproduction script hash mismatch")
    require(LEAN.is_file(), "pinned Lean binary missing")
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    require(head == inputs["sourceCommit"], "source HEAD moved; freeze a new input revision")
    target_input = inputs["sources"]["target"]
    target_source = REPO / target_input["path"]
    require(sha(target_source) == target_input["sha256"], "target source hash mismatch")
    build_copy = REPO / inputs["sources"]["buildCopy"]["path"]
    require(sha(build_copy) == inputs["sources"]["buildCopy"]["sha256"], "build-copy source hash mismatch")
    require(target_source.read_bytes() == build_copy.read_bytes(), "target and build copy are not byte-identical")
    target_lines = target_source.read_text(encoding="utf-8").splitlines()
    require(target_lines[target_input["targetLine"] - 1] == target_input["targetSignature"],
            "target signature/line mismatch")
    require(target_lines[target_input["targetEndLine"] - 1] == target_input["targetProofSignature"],
            "target proof signature/end-line mismatch")
    require(target_lines[target_input["targetLine"] - 1:target_input["targetEndLine"]]
            == target_input["targetBlock"], "complete target block mismatch")
    exporter = ROOT / inputs["exporter"]["path"]
    require(sha(exporter) == inputs["exporter"]["sha256"], "exporter hash mismatch")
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

    names = theorem_names(target_source.read_text(encoding="utf-8"))
    probe_text = f"import {MODULE}\n" + "".join(f"#print axioms {name}\n" for name in names)
    (out / "AxiomProbe.lean").write_text(probe_text, encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="energy-reduction-") as temporary:
        build = Path(temporary)
        shutil.copyfile(target_source, build / f"{MODULE}.lean")
        shutil.copyfile(out / "AxiomProbe.lean", build / "AxiomProbe.lean")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *caches]))
        env["LEAN_SYSROOT"] = str(LEAN.parent.parent)
        env["PATH"] = str(LEAN.parent) + os.pathsep + env.get("PATH", "")

        target = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o",
                      f"{MODULE}.olean", f"{MODULE}.lean"], build, env)
        compile_log = (f"=== {MODULE} ===\nexitCode=" + str(target.returncode) + "\n"
                       + public_text(target.stdout + target.stderr, build))
        require(target.returncode == 0, "whole-file compile failed; see compile.log")
        compile_log += "ENDE 0\n"
        (out / "compile.log").write_text(compile_log, encoding="utf-8")

        exported = run([str(LEAN), "-DwarningAsError=true", "--run", str(exporter), MODULE], build, env)
        export_log = public_text(exported.stdout + exported.stderr, build)
        (out / "kernel-export.raw.log").write_text(export_log, encoding="utf-8")
        require(exported.returncode == 0, "kernel exporter failed")
        require(export_log.startswith("KERNEL_EXPORT_BEGIN\n") and "KERNEL_EXPORT_END " in export_log,
                "invalid kernel export framing")
        records = [json.loads(line) for line in export_log.splitlines() if line.startswith("{")]
        targets = [record for record in records if record.get("name") == TARGET_NAME]
        require(len(targets) == 1, "exact target record missing or duplicated")
        target_record = targets[0]
        require(target_record.get("kind") == "theorem" and target_record.get("module") == MODULE,
                "target kind/module mismatch")
        acceptance = inputs["acceptance"]
        elaborated = target_record.get("elaboratedType", "")
        require(elaborated and all(substring in elaborated for substring
                in acceptance["elaboratedTypeSubstrings"]), "elaborated target type mismatch")
        if not args.allow_missing_pin:
            require(elaborated == acceptance["elaboratedTypeExact"], "exact elaborated target type mismatch")
        require(set(target_record.get("axioms", [])) == set(acceptance["expectedTargetAxioms"]),
                "exact target axiom set mismatch")
        require(isinstance(target_record.get("typeDeps"), list)
                and isinstance(target_record.get("proofDeps"), list), "dependency arrays missing")
        if acceptance["expectedTypeDepCount"] is not None:
            require(len(target_record["typeDeps"]) == acceptance["expectedTypeDepCount"],
                    "typeDep count differs from fixed inputs")
        if acceptance["expectedProofDepCount"] is not None:
            require(len(target_record["proofDeps"]) == acceptance["expectedProofDepCount"],
                    "proofDep count differs from fixed inputs")
        require(all(dependency in target_record["proofDeps"] for dependency
                in acceptance["requireProofDeps"]), "required component proofDep missing")
        require(all(dependency not in target_record["proofDeps"] for dependency
                in acceptance.get("forbidProofDeps", [])), "forbidden direct proofDep present")
        if args.allow_missing_pin and not PIN.exists():
            record_equals_pin = False
        else:
            pin_records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines()
                           if line.startswith("{")]
            require(len(pin_records) == 1 and pin_records[0].get("name") == TARGET_NAME,
                    "versioned kernel pin missing or ambiguous")
            record_equals_pin = target_record == pin_records[0]
            require(record_equals_pin, "fresh target record differs from the versioned kernel pin")
        allowed = set(inputs["probe"]["allowedAxioms"])
        require(set(target_record.get("axioms", [])) <= allowed, "non-whitelisted target axiom")
        target_line = next(line for line in export_log.splitlines() if line.startswith("{")
                           and json.loads(line).get("name") == TARGET_NAME)
        (out / "target.jsonl").write_text(
            "KERNEL_EXPORT_BEGIN\n" + target_line + "\nKERNEL_EXPORT_END 1\n", encoding="utf-8")

        probed = run([str(LEAN), "AxiomProbe.lean"], build, env)
        probe_log = public_text(probed.stdout + probed.stderr, build)
        (out / "axiom-probe.log").write_text(probe_log, encoding="utf-8")
        require(probed.returncode == 0, "axiom probe failed")
        axiom_lines = [line for line in probe_log.splitlines() if "depends on axioms" in line]
        require(len(axiom_lines) == len(names), "incomplete axiom probe coverage")
        require(TARGET_NAME in axiom_lines[0], "target is not first in axiom probe")
        require(not any("sorryAx" in line for line in axiom_lines), "sorryAx in axiom probe")
        covered: dict[str, set[str]] = {}
        for line in axiom_lines:
            match = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
            require(match is not None, "unparseable axiom line")
            covered[match.group(1)] = {item.strip() for item in match.group(2).split(",") if item.strip()}
        for name in names:
            require(name in covered, f"missing axiom line: {name}")
            require(covered[name] <= allowed, f"non-whitelisted axiom: {name}")
        require(covered[TARGET_NAME] <= allowed, "non-whitelisted target axiom in probe")

        target_olean = build / f"{MODULE}.olean"
        require(target_olean.is_file(), "olean output missing")
        report = {
            "schemaVersion": 1,
            "unit": inputs["unit"],
            "declaration": TARGET_NAME,
            "ok": True,
            "recordEqualsPin": record_equals_pin,
            "noSorryAx": True,
            "sourceCommit": head,
            "sourceSha256": sha(target_source),
            "leanVersion": version.stdout.strip(),
            "packageRevisions": inputs["packageRevisions"],
            "packageCachesUsed": sorted(inputs["packageRevisions"]),
            "exitCodes": {"compile": target.returncode, "kernelExport": exported.returncode,
                          "axiomProbe": probed.returncode},
            "stepExitCodes": {"targetCompile": target.returncode, "kernelExport": exported.returncode,
                              "axiomProbe": probed.returncode},
            "recordCount": len(records),
            "targetRecord": target_record,
            "axiomProbe": {"theoremLemmaCount": len(names), "coveredCount": len(covered),
                           "targetFirst": True, "noSorryAx": True,
                           "targetAxioms": sorted(covered[TARGET_NAME])},
            "artifactSha256": {
                "compileLog": sha(out / "compile.log"),
                "kernelExportLog": sha(out / "kernel-export.raw.log"),
                "axiomProbeLog": sha(out / "axiom-probe.log"),
                "probeSource": sha(out / "AxiomProbe.lean"),
                "targetPin": sha(out / "target.jsonl"),
                "versionedKernelPin": sha(PIN) if PIN.exists() else None,
                "targetOlean": sha(target_olean),
            },
            "boundaries": [
                "Fresh whole-file compile of EnergyReduction only; no local dependency module exists.",
                "No RH proof, physical prediction or empirical validation is tested.",
                "No independent Nanoda replay or external third-party review is claimed.",
                "Two independent official invocations must be compared externally using frozen inputs.",
            ],
        }
        (out / "reproduction.json").write_text(
            json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print("REPRODUCTION_OK", inputs["unit"], "recordEqualsPin", record_equals_pin)
    print("OUTPUT", out)
    print("REPORT_SHA256", sha(out / "reproduction.json"))
    print("TARGET_RECORD", json.dumps(target_record, ensure_ascii=False, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        print(f"REPRODUCTION_FAILED {error}", file=sys.stderr)
        sys.exit(1)
