#!/usr/bin/env python3
"""Fail-closed formal evidence summary for laguerre_limit-c24fe88703.

Verifies two official target runs, two official control runs, the kernel pin,
Git history, direct/indirect consumers and sister-export equality. This script
creates no Lean evidence and does not upgrade cache/coordinator checks to a new
Nanoda replay, external review, RH proof, or public curation completion.
"""
from __future__ import annotations

import datetime as dt
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parent / "beweise-repo"
EV = ROOT / "data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_laguerre_limit.jsonl"
TARGET_SCRIPT = ROOT / "scripts/reproduce_xi_phase_laguerre_limit_unit.py"
CONTROL_SCRIPT = ROOT / "scripts/reproduce_xi_phase_laguerre_limit_controls.py"
ID = "laguerre_limit-c24fe88703"
NAME = "RHPhaseParity.laguerre_limit"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
INTRO = "c42650568430f071d653cdee1f5eee939e126c3e"
SOURCE_REL = "forschung/riemann/xi/XiPhase.lean"
SOURCE_SHA = "504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6"
PIN_SHA = "465da493aa48530c0246d131b9dc60e577e3e25f2e0c0796b90d12b1ec53e4a2"
TARGET_INPUTS_SHA = "638ec7abf607a71584adbe8c09c14089687ccbcb4b79aabf9bc38b6ddd944d81"
CONTROL_INPUTS_SHA = "6b23a19859ab42a2f37a7bb079511b318890a71f3ff8fd1f043174e48f0e1e40"
RUN_SHA = "74671f0b859dfb119d432077e11ba3bdadd4f027c9048c4a13a3444bf51c1da0"
CONTROL_SHA = "2ce869329f4df250acfb262f863d16d166ed8d9dece05ec07284e0a347b3029c"
XI_PHASE_OLEAN_SHA = "642fc428219716ba07125e6e47f0a1b928c7e75250f7194031e7f1aea391a189"
SISTER_PATH = ROOT / "data/proof-atlas/evidence/xi_phase_a_replay_91657a9/kernel-export-full.jsonl"
SISTER_SHA = "cb90f30dc86a0f4435d264b4f051e5e17fd68c945a548a830847ab2fccd8b920"
TYPE_DEP_COUNT = 44
PROOF_DEP_COUNT = 110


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
    fixed = inputs["sources"]["XiPhase"]
    start = fixed["targetLine"] - 1
    end = fixed["targetEndLine"]
    target_bytes = b"".join(source_lines[start:end])
    require(target_bytes.decode("utf-8").splitlines() == fixed["targetBlock"], "target block changed")
    target_sha = hashlib.sha256(target_bytes).hexdigest()

    pin_records = records(PIN)
    require(len(pin_records) == 1 and sha(PIN) == PIN_SHA, "ambiguous/changed pin")
    pin = pin_records[0]
    require(pin["name"] == NAME and pin["module"] == "XiPhase" and pin["kind"] == "theorem", "wrong pin identity")
    require(not pin["isPrivate"] and not pin["isInternal"], "target not public")
    require(pin["axioms"] == ["Classical.choice", "Quot.sound", "propext"], "unexpected axioms")
    require(len(pin["typeDeps"]) == TYPE_DEP_COUNT and len(pin["proofDeps"]) == PROOF_DEP_COUNT, "dependency counts changed")
    require(pin["elaboratedType"] == inputs["acceptance"]["elaboratedTypeExact"], "type differs from frozen input")
    for dep in inputs["acceptance"]["requireProofDeps"]:
        require(dep in pin["proofDeps"], f"required proofDep missing: {dep}")
    for dep in inputs["acceptance"]["forbidProofDeps"]:
        require(dep not in pin["proofDeps"], f"forbidden proofDep: {dep}")
    for dep in inputs["acceptance"].get("forbidTypeDeps", []):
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
        require(report["recordCount"] == 15, f"{run} incomplete export")
        require(report["axiomProbe"]["coveredCount"] == report["axiomProbe"]["declarationCount"] == 15, f"{run} incomplete probe")
        require(report["axiomProbe"]["targetFirst"] and report["axiomProbe"]["noSorryAx"], f"{run} probe not target-first/clean")
        require(report["axiomProbe"]["warningAsError"] is False and not report["axiomProbe"]["warningTextPresent"], f"{run} unexpected probe warning scope")
        require(report["replayCache"]["closureCount"] == 20, f"{run} cache closure changed")
        require([m["module"] for m in report["freshModules"]] == ["XiCenter", "XiTransverse", "XiPhase"], f"{run} fresh module scope")
        require(all(m["exitCode"] == 0 for m in report["freshModules"]), f"{run} fresh compile exit")
        require(report["artifactSha256"]["targetOlean"] == XI_PHASE_OLEAN_SHA, f"{run} olean hash")
        require("warning:" not in (directory / "compile.log").read_text(encoding="utf-8"), f"{run} strict compile warned")
        require("warning:" not in (directory / "kernel-export.raw.log").read_text(encoding="utf-8"), f"{run} export warned")
        require("warning:" not in (directory / "axiom-probe.log").read_text(encoding="utf-8"), f"{run} probe warned")
        run_reports.append(report)
    for name in text_files:
        require((EV / "official-run1" / name).read_bytes() == (EV / "official-run2" / name).read_bytes(), f"official artifact differs: {name}")

    # The hash-pinned cache is checked against the replay receipt, while only
    # the three declared modules are treated as freshly compiled.
    quittung_path = ROOT.parent / ".local/share/beweise-main-full-20261221/quittung.json"
    require(sha(quittung_path) == inputs["replayCache"]["quittungSha256"], "replay receipt changed")
    quittung = json.loads(quittung_path.read_text(encoding="utf-8"))
    by_module = {m["modul"]: m for m in quittung["module"]}
    for row in run_reports[0]["freshModules"]:
        require(row["oleanSha256"] == by_module[row["module"]]["olean_sha256"], f"fresh/cache olean mismatch: {row['module']}")
        require(row["sourceSha256"] == by_module[row["module"]]["source_sha256"], f"fresh/cache source mismatch: {row['module']}")
    cache_doc = json.loads((EV / "official-run1/cache-closure.json").read_text(encoding="utf-8"))
    require(cache_doc["closureCount"] == 20 and len(cache_doc["modules"]) == 20, "cache closure document incomplete")
    require(all(m["status"] == "STRENG_NANODA" and m["exit"] == 0 for m in cache_doc["modules"]), "cache status not strict")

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
        require(report["constructionChecks"] == ["target_reapplication", "target_limit_unique", "independent_chain_no_target"], f"{run} construction inventory")
        require(report["independentChainUsesTarget"] is False, f"{run} independent chain uses target")
        require(all(set(value) == {"Classical.choice", "Quot.sound", "propext"} for value in report["constructionCheckAxioms"].values()), f"{run} construction axioms")
        require(report["exitCodes"]["construction"] == 0 and report["exitCodes"]["constructionProbe"] == 0, f"{run} positive control exits")
        require(report["exitCodes"]["sorryControl"] != 0 and report["exitCodes"]["brokenTarget"] != 0, f"{run} negative control exits")
        require(all(report["exitCodes"][f"target{m}"] == 0 for m in ("XiCenter", "XiTransverse", "XiPhase")), f"{run} fresh target exits")
        control_reports.append(report)
    control_files = sorted(path.name for path in (EV / "official-control-run1").iterdir() if path.is_file())
    require(len(control_files) == 10, "unexpected control artifact inventory")
    for name in control_files:
        require((EV / "official-control-run1" / name).read_bytes() == (EV / "official-control-run2" / name).read_bytes(), f"control artifact differs: {name}")

    # Revision-bound history: one tracked path, one changing commit, and two
    # byte-identical snapshots (introduction and HEAD).
    (EV / "history").mkdir(parents=True, exist_ok=True)
    log = git("log", "--all", "--format=%H", "--", SOURCE_REL)
    require(log.returncode == 0 and log.stdout.splitlines() == [INTRO], "target path history changed")
    tracked = git("ls-files", "*XiPhase.lean")
    require(tracked.returncode == 0 and tracked.stdout.splitlines() == [SOURCE_REL], "tracked target copy inventory changed")
    history_results = []
    for commit, label, relation in ((INTRO, "c426505", "exact_target_path_introduced"), (COMMIT, "HEAD", "exact_target_path_head")):
        shown = subprocess.run(["git", "-C", str(REPO), "show", f"{commit}:{SOURCE_REL}"], capture_output=True, check=False)
        require(shown.returncode == 0 and hashlib.sha256(shown.stdout).hexdigest() == SOURCE_SHA, f"history source mismatch: {label}")
        snapshot = EV / "history" / f"{label}.XiPhase.lean"
        snapshot.write_bytes(shown.stdout)
        require(b"".join(shown.stdout.splitlines(keepends=True)[start:end]) == target_bytes, f"history target block mismatch: {label}")
        history_results.append({"commit": commit, "path": SOURCE_REL, "pathRelation": relation,
                                "snapshot": artifact(snapshot), "sourceSha256": SOURCE_SHA,
                                "targetBlockByteIdentical": True})

    # Textual and kernel dependency consumer scans are reported separately.
    grep = git("grep", "-n", "laguerre_limit", "HEAD", "--", "*.lean")
    require(grep.returncode == 0, "consumer grep failed")
    grep_lines = grep.stdout.splitlines()
    expected_lines = [
        "HEAD:forschung/riemann/xi/XiPhase.lean:94:theorem laguerre_limit (t : ℝ) :",
        "HEAD:forschung/riemann/xi/XiPhase.lean:111:#print axioms RHPhaseParity.laguerre_limit",
    ]
    require(grep_lines == expected_lines, "textual consumer inventory changed")
    external = git("grep", "-n", "RHPhaseParity.laguerre_limit", "HEAD", "--", "*.lean", f":(exclude){SOURCE_REL}")
    require(external.returncode == 1 and not external.stdout, "unexpected external qualified consumer")
    module_refs = git("grep", "-n", "import XiPhase", "HEAD", "--", "*.lean")
    require(module_refs.stdout.splitlines() == ["HEAD:forschung/riemann/xi/XiKernel.lean:1:import XiPhase"], "module import inventory changed")
    all_records = records(EV / "official-run1/kernel-export.raw.log")
    direct_kernel = [r["name"] for r in all_records if NAME in r.get("proofDeps", []) or NAME in r.get("typeDeps", [])]
    require(direct_kernel == [], "kernel consumer inventory changed")
    require(all(NAME not in r.get("proofDeps", []) for r in all_records if r["name"] == NAME), "self dependency")
    boundary_record = next(r for r in all_records if r["name"] == "RHPhaseParity.laguerre_boundary")
    require("RHPhaseParity.laguerre_limit" not in boundary_record.get("proofDeps", [])
            and "RHPhaseParity.laguerre_limit" not in boundary_record.get("typeDeps", []),
            "predecessor laguerre_boundary depends on its consumer laguerre_limit (circularity)")
    limit_record = next(r for r in all_records if r["name"] == NAME)
    require("RHPhaseParity.laguerre_boundary" in limit_record.get("proofDeps", []),
            "laguerre_limit does not route through its verified predecessor laguerre_boundary")

    # Sister-export comparison (comparison only, not new verification).
    require(sha(SISTER_PATH) == SISTER_SHA, "sister export changed")
    sister_matches = [r for r in records(SISTER_PATH) if r.get("name") == NAME]
    require(len(sister_matches) == 1 and sister_matches[0] == pin, "sister target record mismatch")
    require(sha(EV / "official-run1/kernel-export.raw.log") == SISTER_SHA, "fresh full export differs from sister export")

    now = dt.datetime.now(dt.timezone.utc).isoformat()
    runs_summary = [{"run": run, "rawLog": artifact(EV / run / "kernel-export.raw.log"),
                     "reproduction": artifact(EV / run / "reproduction.json"),
                     "compileLog": artifact(EV / run / "compile.log"),
                     "axiomProbeLog": artifact(EV / run / "axiom-probe.log"),
                     "cacheClosure": artifact(EV / run / "cache-closure.json"),
                     "targetPin": artifact(EV / run / "target.jsonl")}
                    for run in ("official-run1", "official-run2")]
    controls_summary = [{"run": run, "reproduction": artifact(EV / run / "reproduction.json")}
                        for run in ("official-control-run1", "official-control-run2")]
    source_record = {
        "schemaVersion": 1, "unit": ID, "declaration": NAME,
        "sourceCommit": COMMIT, "repoHeadAtLastValidationTime": head,
        "sourcePath": SOURCE_REL, "sourceSha256": SOURCE_SHA, "sourceBytes": len(source_bytes),
        "declarationLines": f"{fixed['targetLine']}-{fixed['targetEndLine']}",
        "targetBlockBytes": len(target_bytes), "targetBlockSha256": target_sha,
        "record": {"name": pin["name"], "module": pin["module"], "kind": pin["kind"],
                   "typeDepCount": TYPE_DEP_COUNT, "proofDepCount": PROOF_DEP_COUNT, "axioms": pin["axioms"],
                   "elaboratedType": pin["elaboratedType"], "typeDeps": pin["typeDeps"], "proofDeps": pin["proofDeps"]},
        "pin": artifact(PIN), "fixedInputs": artifact(EV / "reproduction-inputs.json"),
        "reproductionScript": artifact(TARGET_SCRIPT), "runs": runs_summary,
        "recordsDeepEqual": True, "officialTextArtifactsByteIdentical": text_files,
        "targetOleanSha256BothRuns": XI_PHASE_OLEAN_SHA, "leanVersion": run_reports[0]["leanVersion"],
        "mathlibRevision": inputs["packageRevisions"]["mathlib"], "packageRevisions": inputs["packageRevisions"],
        "warningScope": {"strictFreshCompileWarningAsError": True, "strictCompileWarnings": 0,
                         "kernelExportWarnings": 0, "axiomProbeWarningAsError": False,
                         "axiomProbeWarnings": 0, "probeCoverage": 15,
                         "note": "Probe intentionally covers all 15 constants including helpers without warningAsError; no warning occurred. Three modules were freshly compiled under warningAsError=true."},
        "cacheBoundary": {"closureCount": 20, "role": "HASH_PINNED_DEPENDENCY_CACHE_NOT_FRESHLY_REBUILT",
                          "quittung": {"path": "workspace-local:.local/share/beweise-main-full-20261221/quittung.json", "sha256": sha(quittung_path)},
                          "freshModules": ["XiCenter", "XiTransverse", "XiPhase"],
                          "freshOleanHashesMatchReplayReceipt": True},
        "negativeControls": {"fixedInputs": artifact(EV / "negative-controls/reproduction-inputs.json"),
                             "script": artifact(CONTROL_SCRIPT), "runs": controls_summary,
                             "artifactsByteIdentical": control_files,
                             "constructionChecks": control_reports[0]["constructionChecks"],
                             "independentChainUsesTarget": False,
                             "injectedAxiomDetectedAndRejected": True, "sorryStrictCompileRejected": True,
                             "signMutatedTargetStrictCompileRejected": True, "controlRevision": 1},
        "preexistingEvidence": [{"comparison": artifact(SISTER_PATH), "recordDeepEqualToNewPin": True,
                                 "fullFreshExportByteIdentical": True,
                                 "role": "SISTER_EVIDENCE_COMPARISON_ONLY_NOT_NEW_VERIFICATION"}],
        "consumerScan": {"textualScope": "git grep laguerre_limit am getrackten Lean-Bestand von HEAD",
                         "textualLines": grep_lines, "externalFullyQualifiedReferences": [],
                         "moduleReferenceLines": module_refs.stdout.splitlines(),
                         "directKernelConsumers": direct_kernel,
                         "indirectConsumers": [],
                         "targetDependsOnConsumers": False,
                         "predecessorDependency": "RHPhaseParity.laguerre_boundary (bereits formal verifiziert und oeffentlich publiziert)",
                         "note": "XiKernel importiert das Modul, referenziert das Ziel aber nicht direkt. laguerre_limit hat innerhalb des 15-Record-Exports keine Konsumenten und es existieren keine externen qualifizierten Referenzen. laguerre_limit routet nachweislich durch den bereits formal verifizierten Vorgaenger laguerre_boundary (in proofDeps); laguerre_boundary referenziert laguerre_limit umgekehrt in keinen proofDeps/typeDeps (Antizirkularitaet beide Richtungen). Kein Anspruch ueber externe Repositories."},
        "evidenceStatus": "FORMAL_VERIFIED_TWO_OFFICIAL_TARGET_RUNS_AND_TWO_CONTROL_RUNS_CURATION_PENDING",
        "scope": "Nur laguerre_limit-c24fe88703 / RHPhaseParity.laguerre_limit. Zwei frische Coordinator-Läufe mit je drei frisch kompilierten Modulen, 20 Modulen hash-gepinntem Abhängigkeitscache, Kernel-Export und 15 Axiom-Proben sowie zwei byte-identische Kontrollläufe. Kein neuer Nanoda-Replay, kein Gesamt-Repository-Build, keine externe Drittprüfung, keine öffentliche Kuration und kein RH-/Sign-Gate-/M1/T09-/SSZ-Abschluss.",
        "failedAttempts": [],
        "failedAttemptsNote": "Keine fehlgeschlagenen Versuche: Target-Preliminary-01, Kontroll-Discovery-Pretest und alle offiziellen Läufe waren beim ersten Versuch grün. Die preservierten Nicht-offiziellen Läufe sind gesondert aufgeführt.",
        "preservedNonOfficialRuns": [
            {"path": "data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722/preliminary-target-validation-01",
             "reason": "Grüner Target-Preliminary-Lauf vor dem Freeze (recordEqualsPin=False, Pin existierte noch nicht); als PRELIMINARY_NOT_OFFICIAL preserviert und im Freeze hash-gebunden. Kein offizieller Nachweis."},
            {"path": "data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722/preliminary-control-discovery-pretest",
             "reason": "Grüner Kontroll-Discovery-Lauf mit bewusst leeren Broken-Target-Log-Substrings; die tatsächlichen Log-Inhalte wurden inspected und die Required-Substrings erst danach vor official-control-run1/run2 eingefroren. Kein offizieller Nachweis."}
        ],
        "createdAt": now,
    }
    (EV / "source-record.json").write_text(json.dumps(source_record, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    history = {"schemaVersion": 1, "unit": ID, "declaration": NAME,
               "lineRange": f"{fixed['targetLine']}-{fixed['targetEndLine']}",
               "targetBlockBytes": len(target_bytes), "targetBlockSha256": target_sha,
               "method": "Git show aus Einführung c426505 und HEAD 0bf3722 am exakten Zielpfad; volle Datei und Zielblock byte-weise geprüft.",
               "results": history_results,
               "scope": "Genau eine getrackte XiPhase.lean und genau ein die Datei verändernder Commit in --all. Beide Snapshots sind byte-identisch und mit dem frisch kompilierten HEAD-Stand identisch; keine separate historische Neukompilierung nötig. Kein Anspruch über andere Pfade/Repositories.",
               "createdAt": now}
    (EV / "history-verification.json").write_text(json.dumps(history, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    summary = {"schemaVersion": 1, "unit": ID, "declaration": NAME, "ok": True,
               "status": "FORMAL_VERIFIED_CURATION_PENDING", "sourceRecord": artifact(EV / "source-record.json"),
               "historyVerification": artifact(EV / "history-verification.json"),
               "targetRunsByteIdentical": text_files, "controlRunsByteIdentical": control_files,
               "recordEqualsPin": True, "noSorryAx": True, "publicCurationComplete": False,
               "rhOrSignGateClosureClaimed": False, "createdAt": now}
    (EV / "evidence-summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("XI_PHASE_LAGUERRE_LIMIT_EVIDENCE_SUMMARY_OK", ID)
    print("SOURCE_RECORD_SHA256", sha(EV / "source-record.json"))
    print("HISTORY_SHA256", sha(EV / "history-verification.json"))
    print("SUMMARY_SHA256", sha(EV / "evidence-summary.json"))
    print("TARGET_BLOCK_SHA256", target_sha)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as error:
        print(f"EVIDENCE_SUMMARY_FAILED {error}", file=__import__("sys").stderr)
        raise SystemExit(1)
