#!/usr/bin/env python3
"""Fresh-compile modules and extract every Lean environment constant.

Usage:
  LEAN_PATH=... python3 scripts/lean_environment_inventory.py INPUT.json OUT_DIR

INPUT.json contains repo-relative module/root/source/sha256 records. OUT_DIR must
not exist. The run writes sanitized evidence and distinguishes this coordinator
compile/environment extraction from independent kernel, Nanoda and math review.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

PORTAL = Path(__file__).resolve().parent.parent
REPO = Path(os.environ.get("BEWEISE_REPO", PORTAL.parent / "beweise-repo")).resolve()
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
KIND_BY_CONSTRUCTOR = {
    "axiomInfo": "axiom",
    "defnInfo": "def",
    "thmInfo": "theorem",
    "opaqueInfo": "opaque",
    "quotInfo": "quot",
    "inductInfo": "inductive",
    "ctorInfo": "constructor",
    "recInfo": "recursor",
}


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha_file(path: Path) -> str:
    return sha_bytes(path.read_bytes())


def dump(path: Path, value) -> None:
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def audit_source(module_names: list[str]) -> str:
    names = ", ".join(f"`{name}" for name in module_names)
    imports = "\n".join(f"import {name}" for name in module_names)
    constructors = "\n".join(
        f'        | .{constructor} _ => "{kind}"'
        for constructor, kind in KIND_BY_CONSTRUCTOR.items()
    )
    return f'''import Lean
{imports}

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let moduleNames : List Name := [{names}]
  let mut total : Nat := 0
  for moduleName in moduleNames do
    let some idx := env.getModuleIdx? moduleName | throwError "audited module missing: {{moduleName}}"
    let mut count : Nat := 0
    for (n, ci) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        let kind := match ci with
{constructors}
        let ty ← liftTermElabM (Meta.ppExpr ci.type)
        let valueText ← match ci.value? true with
          | some expr => do
            let text ← liftTermElabM (Meta.ppExpr expr)
            pure (toString text)
          | none => pure ""
        let axioms ← Lean.collectAxioms n
        let row := Json.mkObj [
          ("module", toJson (toString moduleName)),
          ("name", toJson (toString n)),
          ("kind", toJson kind),
          ("type", toJson (toString ty)),
          ("value", toJson valueText),
          ("axioms", toJson (axioms.map toString)),
          ("levelParams", toJson (ci.levelParams.map toString)),
          ("isUnsafe", toJson ci.isUnsafe),
          ("isPartial", toJson ci.isPartial)
        ]
        logInfo m!"LEAN_INVENTORY_ROW {{row.compress}}"
        count := count + 1
        total := total + 1
    logInfo m!"LEAN_INVENTORY_MODULE_END {{moduleName}} {{count}}"
  logInfo m!"LEAN_INVENTORY_END {{total}}"
'''


def main() -> int:
    if len(sys.argv) != 3:
        print("Usage: LEAN_PATH=... python3 scripts/lean_environment_inventory.py INPUT.json OUT_DIR", file=sys.stderr)
        return 2
    spec_path = Path(sys.argv[1]).resolve()
    out = Path(sys.argv[2]).resolve()
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    lean_option = os.environ.get("LEAN_BIN") or shutil.which("lean")
    lean = Path(lean_option).resolve() if lean_option else Path("")
    lean_path = os.environ.get("LEAN_PATH", "")
    if not lean.is_file() or not lean_path:
        raise SystemExit("LEAN_BIN (or lean on PATH) and LEAN_PATH are required")
    if out.exists():
        raise SystemExit("OUT_DIR must not exist for a fresh fixed-input run")
    out.mkdir(parents=True)
    commit = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    if commit != spec["sourceCommit"]:
        raise SystemExit(f"source commit mismatch: {commit} != {spec['sourceCommit']}")
    modules = spec["modules"]
    if len({module["module"] for module in modules}) != len(modules):
        raise SystemExit("duplicate module name in fixed inputs")
    for module in modules:
        source = REPO / module["source"]
        if sha_file(source) != module["sha256"]:
            raise SystemExit(f"source hash mismatch: {module['source']}")
        if Path(module["source"]).stem != module["module"]:
            raise SystemExit(f"module/source stem mismatch: {module['module']}")

    env = os.environ.copy()
    env["LEAN_PATH"] = f"{out}:{lean_path}"
    path_entries = lean_path.split(":")

    lean_libdir = subprocess.check_output([str(lean), "--print-libdir"], text=True).strip()

    def sanitized(text: str) -> str:
        text = text.replace(str(REPO), "<repo>").replace(str(out), "<out>")
        for index, entry in enumerate(path_entries):
            if entry:
                text = text.replace(entry, f"<lean-path-{index}>")
        for private in sorted({lean_libdir, str(lean), str(lean.parent), str(lean.parent.parent)}, key=len, reverse=True):
            if private:
                text = text.replace(private, "<lean-toolchain>")
        return text

    def run(command: list[str], cwd: Path) -> subprocess.CompletedProcess:
        return subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True)

    compile_records = []
    for module in modules:
        name = module["module"]
        root = REPO / module["root"]
        source = REPO / module["source"]
        olean = out / f"{name}.olean"
        warning_as_error = module.get("warningAsError", True)
        command = [str(lean)]
        if warning_as_error:
            command.append("-DwarningAsError=true")
        command += ["-R", str(root), "-o", str(olean), str(source)]
        result = run(command, REPO)
        log = sanitized(result.stdout + result.stderr)
        (out / f"{name}.compile.log").write_text(log, encoding="utf-8")
        compile_records.append({
            "module": name,
            "source": module["source"],
            "sha256": module["sha256"],
            "warningAsError": warning_as_error,
            "verificationClass": "strict-coordinator-compile" if warning_as_error else "historical-elaboration-not-strict-verification",
            "exitCode": result.returncode,
            "oleanCreated": olean.is_file(),
            "oleanSha256": sha_file(olean) if olean.is_file() else None,
            "compileLogSha256": sha_bytes(log.encode()),
        })
        # Historical compile failures remain visible and do not prevent extraction
        # from the other fixed-input modules. The final status stays not-ok.

    # Negative controls are separate from target modules and never hidden in the
    # target axiom union. Sorry must fail warning-as-error; a custom axiom must be
    # visible in the environment extraction.
    negative = out / "negative"
    negative.mkdir()
    sorry_source = negative / "SorryControl.lean"
    sorry_source.write_text("import Mathlib\ntheorem inventorySorryControl : False := by sorry\n", encoding="utf-8")
    sorry_result = run([str(lean), "-DwarningAsError=true", "-R", str(negative), "-o", str(negative / "SorryControl.olean"), str(sorry_source)], REPO)
    sorry_log = sanitized(sorry_result.stdout + sorry_result.stderr)
    (out / "negative/sorry-control.log").write_text(sorry_log, encoding="utf-8")
    sorry_ok = sorry_result.returncode != 0 and "sorry" in sorry_log

    axiom_source = out / "AxiomControl.lean"
    axiom_source.write_text("import Mathlib\naxiom inventoryAxiomControl : False\n", encoding="utf-8")
    axiom_result = run([str(lean), "-DwarningAsError=true", "-R", str(out), "-o", str(out / "AxiomControl.olean"), str(axiom_source)], REPO)
    axiom_log = sanitized(axiom_result.stdout + axiom_result.stderr)
    (out / "negative/axiom-control-compile.log").write_text(axiom_log, encoding="utf-8")
    if axiom_result.returncode != 0:
        raise SystemExit("custom axiom control did not compile as expected")

    target_names = [record["module"] for record in compile_records if record["exitCode"] == 0 and record["oleanCreated"]]
    if not target_names:
        raise SystemExit("no fixed-input module compiled; no environment extraction is possible")
    all_names = target_names + ["AxiomControl"]
    audit = audit_source(all_names)
    audit_path = out / "EnvironmentAudit.lean"
    audit_path.write_text(audit, encoding="utf-8")
    audit_result = run([str(lean), "-DwarningAsError=true", str(audit_path)], out)
    raw_audit = sanitized(audit_result.stdout + audit_result.stderr)
    (out / "environment.raw.log").write_text(raw_audit, encoding="utf-8")
    if audit_result.returncode != 0:
        raise SystemExit("environment audit failed; see sanitized environment.raw.log")

    rows = []
    for line in raw_audit.splitlines():
        match = re.search(r"LEAN_INVENTORY_ROW (\{.*\})\s*$", line)
        if match:
            rows.append(json.loads(match.group(1)))
    module_end_counts = {
        match.group(1): int(match.group(2))
        for match in re.finditer(r"LEAN_INVENTORY_MODULE_END (\S+) (\d+)", raw_audit)
    }
    total_match = re.search(r"LEAN_INVENTORY_END (\d+)", raw_audit)
    if not total_match or int(total_match.group(1)) != len(rows):
        raise SystemExit("environment row total mismatch")
    actual_counts = Counter(row["module"] for row in rows)
    if actual_counts != Counter(module_end_counts):
        raise SystemExit(f"module row counts differ: {actual_counts} != {module_end_counts}")
    for module, count in actual_counts.items():
        names = [row["name"] for row in rows if row["module"] == module]
        if len(names) != len(set(names)):
            raise SystemExit(f"duplicate environment constant in {module}")

    target_rows = [row for row in rows if row["module"] in target_names]
    control_rows = [row for row in rows if row["module"] == "AxiomControl"]
    target_axioms = sorted({axiom for row in target_rows for axiom in row["axioms"]})
    control_axioms = sorted({axiom for row in control_rows for axiom in row["axioms"]})
    axiom_control_ok = any("inventoryAxiomControl" in row["name"] and "inventoryAxiomControl" in row["axioms"] for row in control_rows)
    whitelist_ok = set(target_axioms) <= ALLOWED_AXIOMS
    for row in rows:
        row["sourcePositionStatus"] = "not-available-from-ConstantInfo; InfoTree extraction remains separate"
        row["verificationScope"] = "fresh coordinator compile and Lean environment extraction only"
    dump(out / "declarations.json", {
        "sourceCommit": commit,
        "count": len(rows),
        "targetCount": len(target_rows),
        "controlCount": len(control_rows),
        "items": rows,
    })
    all_compiled = all(record["exitCode"] == 0 and record["oleanCreated"] for record in compile_records)
    extraction_ok = all_compiled and sorry_ok and axiom_control_ok and bool(target_rows)
    strict_verification_ok = all_compiled and all(record["warningAsError"] for record in compile_records) and whitelist_ok
    summary = {
        "schemaVersion": 1,
        "sourceCommit": commit,
        "generatedAt": datetime.now(timezone.utc).isoformat(),
        "inputs": {
            "spec": spec_path.name,
            "specRevision": spec.get("revision", 1),
            "specSha256": sha_file(spec_path),
            "extractorSha256": sha_file(Path(__file__)),
            "auditSha256": sha_file(audit_path),
            "leanVersion": subprocess.check_output([str(lean), "--version"], text=True).strip(),
            "leanPathSha256": sha_bytes(lean_path.encode()),
            "leanPathEntryCount": len(path_entries),
        },
        "compileRecords": compile_records,
        "requestedModuleCount": len(modules),
        "compiledModuleCount": len(target_names),
        "failedModules": [record["module"] for record in compile_records if record["exitCode"] != 0 or not record["oleanCreated"]],
        "environment": {
            "rawLogSha256": sha_bytes(raw_audit.encode()),
            "rowCount": len(rows),
            "targetRowCount": len(target_rows),
            "moduleRowCounts": dict(sorted(actual_counts.items())),
            "targetKindCounts": dict(sorted(Counter(row["kind"] for row in target_rows).items())),
            "allKindCounts": dict(sorted(Counter(row["kind"] for row in rows).items())),
        },
        "axioms": {
            "targetUnion": target_axioms,
            "allowed": sorted(ALLOWED_AXIOMS),
            "targetWhitelistOk": whitelist_ok,
            "controlUnion": control_axioms,
        },
        "negativeControls": {
            "sorryWarningAsErrorRejected": sorry_ok,
            "customAxiomDetected": axiom_control_ok,
        },
        "verificationScope": "Fresh coordinator compilation and Lean environment constant extraction. Modules marked historical-elaboration-not-strict-verification were compiled without warning-as-error and are not strict verification. No independent kernel replay, Nanoda run, InfoTree/goals extraction, mathematical review or curation completion is claimed.",
        "environmentExtractionOk": extraction_ok,
        "strictVerificationOk": strict_verification_ok,
        "ok": extraction_ok and whitelist_ok,
    }
    dump(out / "summary.json", summary)
    dump(out / "compile-records.json", compile_records)
    # Oleans are build products, not public evidence. Their hashes are recorded;
    # remove binaries after the environment audit so only reproducible text/JSON
    # artifacts remain in the evidence directory.
    for olean in out.rglob("*.olean"):
        olean.unlink()
    print(json.dumps({
        "ok": summary["ok"],
        "strictVerificationOk": strict_verification_ok,
        "modules": len(modules),
        "compiledModules": len(target_names),
        "failedModules": summary["failedModules"],
        "targetRows": len(target_rows),
        "kindCounts": summary["environment"]["targetKindCounts"],
        "targetAxioms": target_axioms,
        "sorryControl": sorry_ok,
        "axiomControl": axiom_control_ok,
        "out": str(out),
    }, ensure_ascii=False, indent=2))
    return 0 if summary["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
