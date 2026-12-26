#!/usr/bin/env python3
"""Fail-closed formal evidence summary for a_ramp-6b7a7389f5.

Verifies two official target runs, two official control runs, the kernel pin,
Git history, in-module vs external consumers, and anti-circularity. This script
creates no Lean evidence and does not upgrade historical receipt checks to a
new Nanoda replay, external review, PNT/RH proof, or public completion.
"""
from __future__ import annotations

import datetime as dt
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parent / "beweise-repo"
EV = ROOT / "data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722"
PIN = ROOT / "data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl"
TARGET_SCRIPT = ROOT / "scripts/reproduce_chebyshev_ramp_a_ramp_unit.py"
CONTROL_SCRIPT = ROOT / "scripts/reproduce_chebyshev_ramp_a_ramp_controls.py"
ID = "a_ramp-6b7a7389f5"
NAME = "RH.ChebyshevRamp.A_ramp"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
INTRO = "cf0e4ba2155ecba87c202ce655167871d6298f5a"
SOURCE_REL = "forschung/riemann/prim-inversion/ChebyshevRamp.lean"
SOURCE_SHA = "119d01d22fe7bae88f6e788cdb873b5c194920e16d17ed62266aa4e8c012825d"
PIN_SHA = "4baa18cd0e7e151f2c95af1294c168f0f3377c204f2d5f05b4347d030f5a00ce"
TARGET_INPUTS_SHA = "71e6209f540b3f465bb19e75f8ad7a10653a23685be74bc6cc499e98e62d9387"
CONTROL_INPUTS_SHA = "c27816030c4f55a6c32fe831d9bd8f6eabb53f56ffb7dccb2cad743f566af670"
RUN_SHA = "45bdebc21992df72f30e10d1e888da56887361587cbf622e61d9f1e9532265f2"
CONTROL_SHA = "fbf09a27f743f54edc2ab5e98b577d37d6566f5c02d78942c3519aa1674bbed8"
OLEAN_SHA = "109157ad6aaa0b5e5cdfba2b06436b51ee04ce3bd0e53c5618ee3e8330c84463"
TYPE_DEP_COUNT = 1
PROOF_DEP_COUNT = 35
RECORD_COUNT = 17


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def rel(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def artifact(path: Path) -> dict[str, str]:
    return {"path": rel(path), "sha256": sha(path)}


def records(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.startswith("{")]


def git(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(["git", "-C", str(REPO), *args], text=True, capture_output=True, check=False)


def main() -> int:
    inputs = json.loads((EV / "reproduction-inputs.json").read_text(encoding="utf-8"))
    control_inputs = json.loads((EV / "negative-controls/reproduction-inputs.json").read_text(encoding="utf-8"))
    require(inputs["status"] == "OFFICIAL_FROZEN_AFTER_PRELIMINARY", "target inputs not frozen")
    require(control_inputs["officialStatus"] == "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2", "control inputs not frozen")
    require(sha(EV / "reproduction-inputs.json") == TARGET_INPUTS_SHA, "target inputs hash changed")
    require(sha(EV / "negative-controls/reproduction-inputs.json") == CONTROL_INPUTS_SHA, "control inputs hash changed")
    require(inputs["unit"] == control_inputs["unit"] == ID, "wrong unit")
    require(inputs["sourceCommit"] == control_inputs["sourceCommit"] == COMMIT, "wrong revision")
    require(sha(TARGET_SCRIPT) == inputs["scriptSha256"], "target script changed")
    require(sha(CONTROL_SCRIPT) == control_inputs["scriptSha256"], "control script changed")
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    require(head == COMMIT, "source HEAD moved")
    require(git("status", "--porcelain").stdout == "", "source worktree not clean")
    source = REPO / SOURCE_REL
    require(sha(source) == SOURCE_SHA, "source hash mismatch")
    source_bytes = source.read_bytes()
    source_lines = source_bytes.splitlines(keepends=True)
    fixed = inputs["sources"]["ChebyshevRamp"]
    start = fixed["targetLine"] - 1
    end = fixed["targetEndLine"]
    target_bytes = b"".join(source_lines[start:end])
    require(target_bytes.decode("utf-8").splitlines() == fixed["targetBlock"], "target block changed")
    target_sha = hashlib.sha256(target_bytes).hexdigest()

    pin_records = records(PIN)
    require(len(pin_records) == 1 and sha(PIN) == PIN_SHA, "ambiguous/changed pin")
    pin = pin_records[0]
    require(pin["name"] == NAME and pin["module"] == "ChebyshevRamp" and pin["kind"] == "def", "wrong pin identity")
    require(not pin["isPrivate"] and not pin["isInternal"], "target not public")
    require(pin["axioms"] == ["Classical.choice", "Quot.sound", "propext"], "unexpected axioms")
    require(len(pin["typeDeps"]) == TYPE_DEP_COUNT and len(pin["proofDeps"]) == PROOF_DEP_COUNT, "dependency counts changed")
    require(pin["elaboratedType"] == inputs["acceptance"]["elaboratedTypeExact"], "type differs from frozen input")
    for dep in inputs["acceptance"]["requireProofDeps"]:
        require(dep in pin["proofDeps"], f"required proofDep missing: {dep}")
    for dep in inputs["acceptance"]["forbidProofDeps"]:
        require(dep not in pin["proofDeps"], f"forbidden proofDep: {dep}")
    for dep in inputs["acceptance"]["forbidTypeDeps"]:
        require(dep not in pin["typeDeps"], f"forbidden typeDep: {dep}")
    require("sorryAx" not in pin["axioms"], "sorryAx in pin")

    run_reports = []
    text_files = ["AxiomProbe.lean", "axiom-probe.log", "cache-closure.json", "compile.log",
                  "kernel-export.raw.log", "reproduction.json", "target.jsonl"]
    for run in ("official-run1", "official-run2"):
        directory = EV / run
        report_path = directory / "reproduction.json"
        require(sha(report_path) == RUN_SHA, f"{run} report hash mismatch")
        report = json.loads(report_path.read_text(encoding="utf-8"))
        require(report["ok"] and report["recordEqualsPin"] and report["noSorryAx"], f"{run} not successful")
        require(report["unit"] == ID and report["sourceCommit"] == COMMIT and report["sourceSha256"] == SOURCE_SHA, f"{run} wrong identity")
        require(report["targetRecord"] == pin, f"{run} record differs from pin")
        require(report["recordCount"] == RECORD_COUNT, f"{run} incomplete export")
        require(report["axiomProbe"]["coveredCount"] == report["axiomProbe"]["declarationCount"] == RECORD_COUNT, f"{run} incomplete probe")
        require(report["axiomProbe"]["targetFirst"] and report["axiomProbe"]["noSorryAx"], f"{run} probe not target-first/clean")
        require(report["replayCache"]["projectOleanCacheUsed"] is False and report["replayCache"]["freshOleanMatchesReceipt"] is True, f"{run} replay receipt mismatch")
        require([m["module"] for m in report["freshModules"]] == ["ChebyshevRamp"], f"{run} fresh module scope")
        require(report["freshModules"][0]["exitCode"] == 0, f"{run} fresh compile exit")
        require(report["artifactSha256"]["targetOlean"] == OLEAN_SHA, f"{run} olean hash")
        require("warning:" not in (directory / "compile.log").read_text(encoding="utf-8"), f"{run} strict compile warned")
        require("warning:" not in (directory / "kernel-export.raw.log").read_text(encoding="utf-8"), f"{run} export warned")
        require("warning:" not in (directory / "axiom-probe.log").read_text(encoding="utf-8"), f"{run} probe warned")
        run_reports.append(report)
    for name in text_files:
        require((EV / "official-run1" / name).read_bytes() == (EV / "official-run2" / name).read_bytes(), f"official artifact differs: {name}")

    quittung_path = ROOT.parent / ".local/share/beweise-main-full-20261221/quittung.json"
    require(sha(quittung_path) == inputs["replayCache"]["quittungSha256"], "replay receipt changed")
    quittung = json.loads(quittung_path.read_text(encoding="utf-8"))
    entry = next(m for m in quittung["module"] if m["modul"] == "ChebyshevRamp")
    require(entry["olean_sha256"] == OLEAN_SHA and entry["source_sha256"] == SOURCE_SHA and entry["status"] == "STRENG_NANODA", "receipt mismatch")

    control_reports = []
    for run in ("official-control-run1", "official-control-run2"):
        directory = EV / run
        report_path = directory / "reproduction.json"
        require(sha(report_path) == CONTROL_SHA, f"{run} report hash mismatch")
        report = json.loads(report_path.read_text(encoding="utf-8"))
        require(report["ok"] and report["unit"] == ID and report["targetPinSha256"] == PIN_SHA, f"{run} failed/identity")
        require(report["targetInputsSha256"] == TARGET_INPUTS_SHA and report["inputsSha256"] == CONTROL_INPUTS_SHA, f"{run} stale inputs")
        require(report["contamination"]["whitelistRejected"] and report["contamination"]["detected"], f"{run} contamination not rejected")
        require(report["sorryControl"]["strictCompileRejected"] and not report["sorryControl"]["oleanProduced"], f"{run} sorry accepted")
        require(report["brokenTarget"]["strictCompileRejected"] and not report["brokenTarget"]["oleanProduced"], f"{run} mutation accepted")
        require(report["independentChainUsesTarget"] is False and report["independentChainIsolatedFromChebyshevRamp"] is True, f"{run} independent chain not isolated")
        require(all(set(value) == {"Classical.choice", "Quot.sound", "propext"} for value in report["constructionCheckAxioms"].values()), f"{run} construction axioms")
        require(report["exitCodes"]["construction"] == 0 and report["exitCodes"]["constructionProbe"] == 0, f"{run} positive control exits")
        require(report["exitCodes"]["independent"] == 0 and report["exitCodes"]["independentProbe"] == 0, f"{run} independent exits")
        require(report["exitCodes"]["sorryControl"] != 0 and report["exitCodes"]["brokenTarget"] != 0, f"{run} negative control exits")
        control_reports.append(report)
    control_files = sorted(path.name for path in (EV / "official-control-run1").iterdir() if path.is_file())
    for name in control_files:
        require((EV / "official-control-run1" / name).read_bytes() == (EV / "official-control-run2" / name).read_bytes(), f"control artifact differs: {name}")

    # Revision-bound history: one tracked path, one changing commit, two byte-identical snapshots.
    (EV / "history").mkdir(parents=True, exist_ok=True)
    log = git("log", "--all", "--format=%H", "--", SOURCE_REL)
    require(log.returncode == 0 and log.stdout.splitlines() == [INTRO], "target path history changed")
    tracked = git("ls-files", "*ChebyshevRamp.lean")
    require(tracked.returncode == 0 and tracked.stdout.splitlines() == [SOURCE_REL], "tracked target copy inventory changed")
    history_results = []
    for commit, label, relation in ((INTRO, "cf0e4ba", "exact_target_path_introduced"), (COMMIT, "HEAD", "exact_target_path_head")):
        shown = subprocess.run(["git", "-C", str(REPO), "show", f"{commit}:{SOURCE_REL}"], capture_output=True, check=False)
        require(shown.returncode == 0 and hashlib.sha256(shown.stdout).hexdigest() == SOURCE_SHA, f"history source mismatch: {label}")
        snapshot = EV / "history" / f"{label}.ChebyshevRamp.lean"
        snapshot.write_bytes(shown.stdout)
        require(b"".join(shown.stdout.splitlines(keepends=True)[start:end]) == target_bytes, f"history target block mismatch: {label}")
        history_results.append({"commit": commit, "path": SOURCE_REL, "pathRelation": relation,
                                "snapshot": artifact(snapshot), "sourceSha256": SOURCE_SHA,
                                "targetBlockByteIdentical": True})

    # External Lean consumers must be empty; in-module consumers recorded honestly.
    external = git("grep", "-n", "A_ramp\\|ChebyshevRamp", "HEAD", "--", "*.lean", f":(exclude){SOURCE_REL}")
    require(external.returncode == 1 and not external.stdout, f"unexpected external Lean consumer: {external.stdout}")
    all_records = records(EV / "official-run1/kernel-export.raw.log")
    in_module_consumers = sorted(r["name"] for r in all_records if NAME in r.get("proofDeps", []) or NAME in r.get("typeDeps", []))
    require(NAME not in in_module_consumers, "self dependency")

    history_doc = {
        "schemaVersion": 1,
        "unit": ID,
        "declaration": NAME,
        "sourcePath": SOURCE_REL,
        "changingCommits": [INTRO],
        "headCommit": COMMIT,
        "targetLineRange": [fixed["targetLine"], fixed["targetEndLine"]],
        "targetBlockBytes": len(target_bytes),
        "targetBlockSha256": target_sha,
        "snapshots": history_results,
    }
    (EV / "history-verification.json").write_text(json.dumps(history_doc, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    source_record_doc = {
        "schemaVersion": 1,
        "unit": ID,
        "declaration": NAME,
        "sourceCommit": COMMIT,
        "sourcePath": SOURCE_REL,
        "sourceSha256": SOURCE_SHA,
        "targetLineRange": [fixed["targetLine"], fixed["targetEndLine"]],
        "targetBlockBytes": len(target_bytes),
        "targetBlockSha256": target_sha,
        "record": {
            "name": pin["name"],
            "module": pin["module"],
            "kind": pin["kind"],
            "isPrivate": pin["isPrivate"],
            "isInternal": pin["isInternal"],
            "elaboratedType": pin["elaboratedType"],
            "axioms": pin["axioms"],
            "typeDepCount": len(pin["typeDeps"]),
            "proofDepCount": len(pin["proofDeps"]),
            "typeDeps": pin["typeDeps"],
            "proofDeps": pin["proofDeps"],
        },
        "inModuleKernelConsumers": in_module_consumers,
        "externalLeanConsumers": [],
        "pin": artifact(PIN),
        "fullExport": artifact(EV / "official-run1/kernel-export.raw.log"),
    }
    (EV / "source-record.json").write_text(json.dumps(source_record_doc, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    now = dt.datetime.now(dt.timezone.utc).isoformat()
    summary_doc = {
        "schemaVersion": 1,
        "ok": True,
        "status": "FORMAL_VERIFIED_CURATION_PENDING",
        "unit": ID,
        "declaration": NAME,
        "sourceCommit": COMMIT,
        "sourceSha256": SOURCE_SHA,
        "targetBlockSha256": target_sha,
        "pin": artifact(PIN),
        "sourceRecord": artifact(EV / "source-record.json"),
        "historyVerification": artifact(EV / "history-verification.json"),
        "targetInputs": artifact(EV / "reproduction-inputs.json"),
        "controlInputs": artifact(EV / "negative-controls/reproduction-inputs.json"),
        "officialTargetRuns": [
            {"run": r, "reproduction": artifact(EV / r / "reproduction.json"),
             "rawLog": artifact(EV / r / "kernel-export.raw.log")}
            for r in ("official-run1", "official-run2")
        ],
        "officialControlRuns": [
            {"run": r, "reproduction": artifact(EV / r / "reproduction.json")}
            for r in ("official-control-run1", "official-control-run2")
        ],
        "controlArtifactCount": len(control_files),
        "inModuleKernelConsumers": in_module_consumers,
        "externalLeanConsumers": [],
        "preservedNonOfficialRuns": [
            "preliminary-target-validation-01",
            "preliminary-target-validation-02",
            "preliminary-control-discovery-pretest",
            "preliminary-control-discovery-pretest-02",
            "preliminary-control-discovery-pretest-03",
            "preliminary-control-discovery-pretest-04",
            "preliminary-control-discovery-pretest-05",
        ],
        "generatedAt": now,
        "boundaries": run_reports[0]["boundaries"],
    }
    (EV / "evidence-summary.json").write_text(json.dumps(summary_doc, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("EVIDENCE_SUMMARY_OK", ID)
    print("SOURCE_RECORD_SHA256", sha(EV / "source-record.json"))
    print("HISTORY_SHA256", sha(EV / "history-verification.json"))
    print("SUMMARY_SHA256", sha(EV / "evidence-summary.json"))
    print("IN_MODULE_CONSUMERS", in_module_consumers)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
