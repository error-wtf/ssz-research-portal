#!/usr/bin/env python3
"""Fresh fixed-input reproduction for laguerre_boundary-476ac6558f / RHPhaseParity.laguerre_boundary.

Compiles XiCenter, XiTransverse and XiPhase from current source in a fresh
 temporary directory, using a separately hash-pinned 20-module dependency
cache. Exports every XiPhase kernel constant with trustLevel 0 and probes all
constants target-first. Preliminary pin creation is not official evidence.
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
EVIDENCE = ROOT / "data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722"
INPUTS = EVIDENCE / "reproduction-inputs.json"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_laguerre_boundary.jsonl"
TARGET = "RHPhaseParity.laguerre_boundary"
MODULE = "XiPhase"
FRESH_MODULES = ("XiCenter", "XiTransverse", "XiPhase")


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def run(command: list[str], cwd: Path, env: dict[str, str], timeout: int = 600) -> subprocess.CompletedProcess:
    return subprocess.run(command, cwd=cwd, env=env, text=True, capture_output=True, check=False, timeout=timeout)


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


def require_no_sorry(source: str) -> None:
    clean = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
    require(not re.search(r"\bsorry\b", clean), "sorry token in fresh source")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True)
    parser.add_argument("--allow-missing-pin", action="store_true")
    args = parser.parse_args()
    out = ROOT / args.out
    require(not out.exists(), "output directory already exists; fresh directory required")
    out.mkdir(parents=True)
    inputs = json.loads(INPUTS.read_text(encoding="utf-8"))
    require(inputs["unit"] == "laguerre_boundary-476ac6558f" and inputs["declaration"] == TARGET, "wrong unit")
    require(sha(Path(__file__).resolve()) == inputs["scriptSha256"], "script hash mismatch")
    require(LEAN.is_file() and REPLAY.is_dir(), "pinned Lean or replay cache missing")
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    require(head == inputs["sourceCommit"], "source HEAD moved")
    version = run([str(LEAN), "--version"], ROOT, os.environ.copy())
    require(version.returncode == 0 and inputs["toolchain"]["leanVersion"] in version.stdout, "Lean version mismatch")
    exporter = ROOT / inputs["exporter"]["path"]
    require(sha(exporter) == inputs["exporter"]["sha256"], "exporter hash mismatch")

    sources: dict[str, Path] = {}
    for name, fixed in inputs["sources"].items():
        path = REPO / fixed["path"]
        require(sha(path) == fixed["sha256"], f"source hash mismatch: {name}")
        sources[name] = path
    target_input = inputs["sources"][MODULE]
    target_lines = sources[MODULE].read_text(encoding="utf-8").splitlines()
    require(target_lines[target_input["targetLine"] - 1] == target_input["targetSignature"], "target signature mismatch")
    require(target_lines[target_input["targetEndLine"] - 1] == target_input["targetProofSignature"], "target end mismatch")
    require(target_lines[target_input["targetLine"] - 1:target_input["targetEndLine"]] == target_input["targetBlock"], "target block mismatch")
    for name in FRESH_MODULES:
        require_no_sorry(sources[name].read_text(encoding="utf-8"))

    # Verify the exact cache closure and current source identity before use.
    replay_input = inputs["replayCache"]
    quittung_path = REPLAY / "quittung.json"
    require(sha(quittung_path) == replay_input["quittungSha256"], "replay quittung hash mismatch")
    quittung = json.loads(quittung_path.read_text(encoding="utf-8"))
    by_module = {m["modul"]: m for m in quittung["module"]}
    by_id = {m["id"]: m for m in quittung["module"]}
    source_checks = []
    for name, fixed in inputs["sources"].items():
        expected = by_module[name]["source_sha256"]
        require(expected == fixed["sha256"], f"current source differs from replay receipt: {name}")
        source_checks.append({"module": name, "path": fixed["path"], "sha256": fixed["sha256"], "matchesReplay": True})
    stack = [by_module["RiemannXiKernel"]["id"]]
    closure: set[str] = set()
    while stack:
        mid = stack.pop()
        if mid in closure:
            continue
        closure.add(mid)
        stack.extend(by_id[mid].get("importe") or [])
    require(len(closure) == replay_input["expectedClosureCount"], "cache closure count mismatch")
    cache_rows = []
    for mid in sorted(closure):
        entry = by_id[mid]
        olean = REPLAY / "bau" / f"{entry['modul']}.olean"
        require(olean.is_file(), f"cache olean missing: {entry['modul']}")
        actual = sha(olean)
        require(actual == entry["olean_sha256"], f"cache olean hash mismatch: {entry['modul']}")
        require(entry.get("exit") == 0 and entry.get("status") == "STRENG_NANODA", f"cache status not strict: {entry['modul']}")
        cache_rows.append({"module": entry["modul"], "oleanSha256": actual, "status": entry["status"], "exit": entry["exit"]})
    closure_doc = {"quittungSha256": sha(quittung_path), "closureCount": len(closure),
                   "sourceChecks": source_checks, "modules": cache_rows,
                   "scope": "Hash-pinned dependency cache only; XiCenter/XiTransverse/XiPhase are freshly compiled below."}
    (out / "cache-closure.json").write_text(json.dumps(closure_doc, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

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

    with tempfile.TemporaryDirectory(prefix="xi-phase-laguerre-boundary-") as temporary:
        build = Path(temporary)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *caches]))
        env["LEAN_SYSROOT"] = str(LEAN.parent.parent)
        env["PATH"] = str(LEAN.parent) + os.pathsep + env.get("PATH", "")
        compile_parts = []
        fresh_rows = []
        exit_codes: dict[str, int] = {}
        for name in FRESH_MODULES:
            shutil.copyfile(sources[name], build / f"{name}.lean")
            compiled = run([str(LEAN), "-j1", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"], build, env)
            exit_codes[f"compile{name}"] = compiled.returncode
            compile_parts.append(f"=== {name} ===\nexitCode={compiled.returncode}\n" + public_text(compiled.stdout + compiled.stderr, build))
            olean = build / f"{name}.olean"
            require(compiled.returncode == 0 and olean.is_file(), f"fresh compile failed: {name}")
            fresh_rows.append({"module": name, "sourceSha256": sha(sources[name]), "exitCode": compiled.returncode,
                               "oleanSha256": sha(olean)})
        compile_log = "\n".join(compile_parts) + "\nENDE 0\n"
        (out / "compile.log").write_text(compile_log, encoding="utf-8")

        exported = run([str(LEAN), "-DwarningAsError=true", "--run", str(exporter), MODULE], build, env)
        exit_codes["kernelExport"] = exported.returncode
        export_log = public_text(exported.stdout + exported.stderr, build)
        (out / "kernel-export.raw.log").write_text(export_log, encoding="utf-8")
        require(exported.returncode == 0 and export_log.startswith("KERNEL_EXPORT_BEGIN\n") and "KERNEL_EXPORT_END " in export_log, "kernel export failed")
        records = [json.loads(line) for line in export_log.splitlines() if line.startswith("{")]
        require(len(records) == inputs["probe"]["expectedKernelRecordCount"], "kernel record count mismatch")
        require(len({r["name"] for r in records}) == len(records), "duplicate kernel constant")
        targets = [r for r in records if r.get("name") == TARGET]
        require(len(targets) == 1, "target record missing or ambiguous")
        record = targets[0]
        acceptance = inputs["acceptance"]
        require(record.get("kind") == acceptance["requireTargetKind"] and record.get("module") == MODULE, "target kind/module mismatch")
        require(not record.get("isPrivate") and not record.get("isInternal"), "target not public")
        elaborated = record.get("elaboratedType", "")
        require(elaborated and all(s in elaborated for s in acceptance["elaboratedTypeSubstrings"]), "elaborated type substring mismatch")
        if not args.allow_missing_pin:
            require(elaborated == acceptance["elaboratedTypeExact"], "exact elaborated type mismatch")
        require(set(record.get("axioms", [])) == set(acceptance["expectedTargetAxioms"]), "target axiom set mismatch")
        if acceptance["expectedTypeDepCount"] is not None:
            require(len(record["typeDeps"]) == acceptance["expectedTypeDepCount"], "typeDep count mismatch")
        if acceptance["expectedProofDepCount"] is not None:
            require(len(record["proofDeps"]) == acceptance["expectedProofDepCount"], "proofDep count mismatch")
        require(all(dep in record["proofDeps"] for dep in acceptance["requireProofDeps"]), "required proofDep missing")
        require(all(dep not in record["proofDeps"] for dep in acceptance["forbidProofDeps"]), "forbidden proofDep present")
        require(all(dep not in record["typeDeps"] for dep in acceptance.get("forbidTypeDeps", [])), "forbidden typeDep present")
        target_line = next(line for line in export_log.splitlines() if line.startswith("{") and json.loads(line).get("name") == TARGET)
        (out / "target.jsonl").write_text("KERNEL_EXPORT_BEGIN\n" + target_line + "\nKERNEL_EXPORT_END 1\n", encoding="utf-8")
        if args.allow_missing_pin and not PIN.exists():
            record_equals_pin = False
        else:
            pin_records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines() if line.startswith("{")]
            require(len(pin_records) == 1 and pin_records[0].get("name") == TARGET, "pin missing or ambiguous")
            record_equals_pin = record == pin_records[0]
            require(record_equals_pin, "fresh record differs from pin")

        names = [TARGET, *[r["name"] for r in records if r["name"] != TARGET]]
        probe_text = f"import {MODULE}\n" + "".join(f"#print axioms {name}\n" for name in names)
        (out / "AxiomProbe.lean").write_text(probe_text, encoding="utf-8")
        shutil.copyfile(out / "AxiomProbe.lean", build / "AxiomProbe.lean")
        # The probe intentionally covers compiler-generated helpers without
        # warningAsError; any linter warning is preserved and disclosed.
        probed = run([str(LEAN), "AxiomProbe.lean"], build, env)
        exit_codes["axiomProbe"] = probed.returncode
        probe_log = public_text(probed.stdout + probed.stderr, build)
        (out / "axiom-probe.log").write_text(probe_log, encoding="utf-8")
        require(probed.returncode == 0, "axiom probe failed")
        lines = [line for line in probe_log.splitlines() if "depends on axioms" in line]
        require(len(lines) == len(names) and TARGET in lines[0], "incomplete or non-target-first probe")
        require("sorryAx" not in probe_log, "sorryAx in probe")
        allowed = set(inputs["probe"]["allowedAxioms"])
        covered: dict[str, set[str]] = {}
        for line in lines:
            match = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
            require(match is not None, "unparseable axiom line")
            covered[match.group(1)] = {x.strip() for x in match.group(2).split(",") if x.strip()}
        for name in names:
            require(name in covered and covered[name] <= allowed, f"missing/non-whitelisted axiom: {name}")
        target_olean = build / f"{MODULE}.olean"
        report = {
            "schemaVersion": 1, "unit": inputs["unit"], "declaration": TARGET,
            "ok": True, "recordEqualsPin": record_equals_pin, "noSorryAx": True,
            "sourceCommit": head, "sourceSha256": sha(sources[MODULE]),
            "leanVersion": version.stdout.strip(), "packageRevisions": inputs["packageRevisions"],
            "replayCache": {"quittungSha256": sha(quittung_path), "closureCount": len(closure),
                            "role": "HASH_PINNED_DEPENDENCY_CACHE_NOT_FRESHLY_REBUILT"},
            "freshModules": fresh_rows, "exitCodes": exit_codes,
            "recordCount": len(records), "targetRecord": record,
            "axiomProbe": {"declarationCount": len(names), "coveredCount": len(covered),
                           "targetFirst": True, "noSorryAx": True, "warningAsError": False,
                           "warningTextPresent": "warning:" in probe_log,
                           "targetAxioms": sorted(covered[TARGET])},
            "artifactSha256": {"cacheClosure": sha(out / "cache-closure.json"),
                               "compileLog": sha(out / "compile.log"),
                               "kernelExportLog": sha(out / "kernel-export.raw.log"),
                               "axiomProbeLog": sha(out / "axiom-probe.log"),
                               "probeSource": sha(out / "AxiomProbe.lean"),
                               "targetPin": sha(out / "target.jsonl"),
                               "versionedKernelPin": sha(PIN) if PIN.exists() else None,
                               "targetOlean": sha(target_olean)},
            "boundaries": [
                "XiCenter, XiTransverse and XiPhase are freshly compiled from current source with warningAsError=true.",
                "The other 20-module import closure is a separately hash-pinned dependency cache, not a fresh whole-repository or Nanoda rebuild.",
                "The axiom probe intentionally runs without warningAsError to cover all 15 constants including compiler-generated helpers; warnings are preserved, not hidden.",
                "No RH proof, sign-gate closure, Laguerre-inequality conclusion, M1/T09/SSZ result, empirical validation or external third-party review is claimed.",
            ],
        }
        (out / "reproduction.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("REPRODUCTION_OK", inputs["unit"], "recordEqualsPin", record_equals_pin)
    print("OUTPUT", out)
    print("REPORT_SHA256", sha(out / "reproduction.json"))
    print("TARGET_RECORD", json.dumps(record, ensure_ascii=False, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        print(f"REPRODUCTION_FAILED {error}", file=sys.stderr)
        sys.exit(1)
