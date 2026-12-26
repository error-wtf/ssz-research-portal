#!/usr/bin/env python3
"""Fresh fixed-input reproduction for a_ramp-6b7a7389f5 / RH.ChebyshevRamp.A_ramp.

ChebyshevRamp imports only Mathlib (zero project-module dependencies), so this
script compiles ChebyshevRamp from current source in a fresh temporary directory
using only pinned Lean packages (no project olean cache). It exports every
ChebyshevRamp kernel constant with trustLevel 0 and probes all constants
target-first. Preliminary pin creation is not official evidence.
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
EVIDENCE = ROOT / "data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722"
INPUTS = EVIDENCE / "reproduction-inputs.json"
PIN = ROOT / "data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl"
TARGET = "RH.ChebyshevRamp.A_ramp"
MODULE = "ChebyshevRamp"
FRESH_MODULES = ("ChebyshevRamp",)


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
    require(inputs["unit"] == "a_ramp-6b7a7389f5" and inputs["declaration"] == TARGET, "wrong unit")
    if not args.allow_missing_pin:
        require(inputs["status"] == "OFFICIAL_FROZEN_AFTER_PRELIMINARY", "inputs not frozen for official run")
        require(sha(Path(__file__).resolve()) == inputs["scriptSha256"], "script hash mismatch")
    elif inputs.get("scriptSha256") is not None:
        require(sha(Path(__file__).resolve()) == inputs["scriptSha256"], "script hash mismatch")
    require(LEAN.is_file() and REPLAY.is_dir(), "pinned Lean or replay receipt directory missing")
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

    # Verify the replay receipt records zero project imports for ChebyshevRamp.
    # No project olean cache is placed on LEAN_PATH below; ChebyshevRamp compiles 100% fresh.
    replay_input = inputs["replayCache"]
    quittung_path = REPLAY / "quittung.json"
    require(sha(quittung_path) == replay_input["quittungSha256"], "replay quittung hash mismatch")
    quittung = json.loads(quittung_path.read_text(encoding="utf-8"))
    by_module = {m["modul"]: m for m in quittung["module"]}
    by_id = {m["id"]: m for m in quittung["module"]}
    entry = by_module[MODULE]
    require(entry["id"] == replay_input["moduleId"], "replay module id mismatch")
    require(entry["source_sha256"] == inputs["sources"][MODULE]["sha256"], "current source differs from replay receipt")
    require((entry.get("importe") or []) == [], "ChebyshevRamp unexpectedly has project imports")
    require(entry.get("exit") == 0 and entry.get("status") == "STRENG_NANODA", "receipt status not strict")
    cache_olean = REPLAY / "bau" / f"{MODULE}.olean"
    require(cache_olean.is_file() and sha(cache_olean) == entry["olean_sha256"], "receipt olean mismatch")
    closure_doc = {
        "quittungSha256": sha(quittung_path),
        "closureCount": 1,
        "projectImports": [],
        "sourceChecks": [{"module": MODULE, "path": inputs["sources"][MODULE]["path"],
                          "sha256": inputs["sources"][MODULE]["sha256"], "matchesReplay": True}],
        "receiptEntry": {"module": MODULE, "id": entry["id"], "oleanSha256": entry["olean_sha256"],
                         "status": entry["status"], "exit": entry["exit"], "nanoda": entry.get("nanoda")},
        "scope": "Receipt comparison only; NO project olean cache is on LEAN_PATH. ChebyshevRamp is compiled 100% fresh against pinned Mathlib packages only.",
    }
    (out / "cache-closure.json").write_text(json.dumps(closure_doc, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    caches: list[Path] = []
    for name, revision in inputs["packageRevisions"].items():
        package = (PACKAGES / name).resolve()
        require(package.is_dir(), f"package missing: {name}")
        actual = subprocess.check_output(["git", "-c", f"safe.directory={package}", "-C", str(package), "rev-parse", "HEAD"], text=True).strip()
        require(actual == revision, f"package revision mismatch: {name}")
        cache = package / ".lake" / "build" / "lib" / "lean"
        if cache.is_dir() and any(cache.rglob("*.olean")):
            caches.append(cache)
    require(any((cache / "Mathlib.olean").is_file() for cache in caches), "Mathlib cache missing")

    with tempfile.TemporaryDirectory(prefix="chebyshev-ramp-a-ramp-") as temporary:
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
        if inputs["probe"]["expectedKernelRecordCount"] is not None:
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
            require(len(record["typeDeps"]) == acceptance["expectedTypeDepCount"], "typeDep count mismatch")
            require(len(record["proofDeps"]) == acceptance["expectedProofDepCount"], "proofDep count mismatch")
        else:
            if acceptance["expectedTargetAxioms"] is not None:
                require(set(record.get("axioms", [])) == set(acceptance["expectedTargetAxioms"]), "target axiom set mismatch")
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
        public_names = [n for n in names if not n.startswith("_private.")]
        private_names = [n for n in names if n.startswith("_private.")]
        probe_lines = [f"import {MODULE}"]
        if private_names:
            probe_lines.append("import Lean")
        for name in public_names:
            probe_lines.append(f"#print axioms {name}")
        if private_names:
            def lean_name_expr(n: str) -> str:
                expr = "Lean.Name.anonymous"
                for part in n.split("."):
                    if part.isdigit():
                        expr = f"(Lean.Name.num {expr} {int(part)})"
                    else:
                        expr = f'(Lean.Name.str {expr} "{part}")'
                return expr
            probe_lines.append("open Lean Elab Command in")
            probe_lines.append("#eval show CommandElabM Unit from do")
            for name in private_names:
                probe_lines.append(f"  let nm := {lean_name_expr(name)}")
                probe_lines.append("  let axs := (← Lean.collectAxioms nm).toList.map toString")
                probe_lines.append('  let joined := String.intercalate ", " axs')
                probe_lines.append('  IO.println s!"\'{nm}\' depends on axioms: [{joined}]"')
        probe_text = "\n".join(probe_lines) + "\n"
        (out / "AxiomProbe.lean").write_text(probe_text, encoding="utf-8")
        shutil.copyfile(out / "AxiomProbe.lean", build / "AxiomProbe.lean")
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
            "replayCache": {"quittungSha256": sha(quittung_path), "closureCount": 1,
                            "projectOleanCacheUsed": False,
                            "receiptOleanSha256": entry["olean_sha256"],
                            "freshOleanMatchesReceipt": sha(target_olean) == entry["olean_sha256"],
                            "role": "RECEIPT_COMPARISON_ONLY_MODULE_COMPILED_100_PERCENT_FRESH"},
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
                "ChebyshevRamp imports only Mathlib (zero project module imports) and is compiled 100% fresh from current source with warningAsError=true.",
                "Mathlib and its pinned Lean packages use their prebuilt lake caches at the recorded git revisions; no new Nanoda replay is executed.",
                "The axiom probe runs without warningAsError to cover every exported constant including compiler-generated helpers; warnings are preserved, not hidden.",
                "No RH proof, PNT proof, explicit-formula closure, M1/T09/SSZ result, empirical validation or external third-party review is claimed.",
            ],
        }
        (out / "reproduction.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("REPRODUCTION_OK", inputs["unit"], "recordEqualsPin", record_equals_pin)
    print("OUTPUT", out)
    print("REPORT_SHA256", sha(out / "reproduction.json"))
    print("RECORD_COUNT", len(records))
    print("TARGET_RECORD", json.dumps(record, ensure_ascii=False, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"REPRODUCTION_FAILED: {exc}", file=sys.stderr)
        raise SystemExit(1)
