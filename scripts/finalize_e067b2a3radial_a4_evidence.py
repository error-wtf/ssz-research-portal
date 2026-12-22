#!/usr/bin/env python3
"""Fail-closed evidence summary for a4-d8afd8733f / E067B2A3Radial.a4.

Verifies two fresh official target runs, two official control runs, the pin,
Git history, qualified consumers and sister exports. Creates no Lean evidence
and does not upgrade Coordinator checks to Nanoda or external review.
"""
from __future__ import annotations

import datetime as dt
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parent / "beweise-repo"
EV = ROOT / "data/proof-atlas/evidence/a4_radial_d8afd8733f_0bf3722"
PIN = ROOT / "data/proof-atlas/kernel-exports/e067b2a3radial_a4.jsonl"
ID = "a4-d8afd8733f"
NAME = "E067B2A3Radial.a4"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
INTRO = "16568c2f877590567ca5e873bbb7d75b7edc41b1"
SOURCE_REL = "eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean"
SOURCE_SHA = "5be7d44901c9600fb618d82db33d3a0d10c0b88c0556219e9fd56775b1a1e5f7"
PIN_SHA = "c0dc3feaff9615a0892c2c41d0dd50c2b5a4574143061a84ba3d21c48d9fdb8c"
TARGET_INPUTS_SHA = "398baa89ba17f602af33be7816e93b7bf7c3ccfa406fb8d05920ade253a1d54a"
CONTROL_INPUTS_SHA = "a21dfe388ab5ddbafc24f527794dbb9c19c179cb042fe8b2c9d53996779e3700"
RUN_SHA = "bd10c01ddaec1d6092a9111543e29d2d7ad3c7554fea30c09c8134718cb80f4c"
CONTROL_SHA = "b7c95cceca6a1f51c48aead04a06cfa442c10e9611de4954488470e22f923704"
OLEAN_SHA = "0341da55877016a5044ac012d3b27eb9ef5dc992347efa0e8d7c1bf1ccbe9372"
TARGET_SCRIPT = ROOT / "scripts/reproduce_e067b2a3radial_a4_unit.py"
CONTROL_SCRIPT = ROOT / "scripts/reproduce_e067b2a3radial_a4_negative_controls.py"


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
    require(inputs["officialStatus"] == control_inputs["officialStatus"] == "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2", "inputs not frozen")
    require(sha(EV / "reproduction-inputs.json") == TARGET_INPUTS_SHA, "target inputs hash changed")
    require(sha(EV / "negative-controls/reproduction-inputs.json") == CONTROL_INPUTS_SHA, "control inputs hash changed")
    require(inputs["unit"] == control_inputs["unit"] == ID, "wrong unit")
    require(inputs["sourceCommit"] == control_inputs["sourceCommit"] == COMMIT, "wrong revision")
    require(sha(TARGET_SCRIPT) == inputs["scriptSha256"] == "ff0e3969f372f90bdf34a7fcbf59404a7c4563d540cf1a02e8e92271841bb4aa", "target script changed")
    require(sha(CONTROL_SCRIPT) == control_inputs["scriptSha256"] == "f934e94ec52ee208b2d553e30e2b6046d9aa8496e9ddb48a5ed83f3885c8c48c", "control script changed")
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    require(head == COMMIT, "source HEAD moved")
    source = REPO / SOURCE_REL
    require(sha(source) == SOURCE_SHA and source.stat().st_size == 2765, "source hash/size mismatch")
    source_bytes = source.read_bytes()
    source_lines = source_bytes.splitlines(keepends=True)
    target_bytes = source_lines[13]
    target_source = target_bytes.decode("utf-8")
    require(target_source == "noncomputable def a4 (f h φ : ℝ → ℝ) (r : ℝ) : ℝ := F φ r * q f h r / 2\n", "target line changed")
    target_sha = hashlib.sha256(target_bytes).hexdigest()

    pin_records = records(PIN)
    require(len(pin_records) == 1 and sha(PIN) == PIN_SHA, "ambiguous/changed pin")
    pin = pin_records[0]
    require(pin["name"] == NAME and pin["module"] == "E067B2A3Radial", "wrong pin record")
    require(pin["kind"] == "def" and not pin["isPrivate"] and not pin["isInternal"], "wrong pin kind/visibility")
    require(pin["axioms"] == ["Classical.choice", "Quot.sound", "propext"], "unexpected axioms")
    require(len(pin["typeDeps"]) == 1 and len(pin["proofDeps"]) == 14, "dependency counts changed")
    require(pin["elaboratedType"] == inputs["acceptance"]["elaboratedTypeExact"] == "(Real → Real) → (Real → Real) → (Real → Real) → Real → Real", "type differs from frozen input")
    for dep in ("E067B2A3Radial.F", "E067B2A3Radial.q", "HDiv.hDiv", "HMul.hMul", "E067B2A3Radial.F._proof_1"):
        require(dep in pin["proofDeps"], f"required proofDep missing: {dep}")
    for dep in inputs["acceptance"]["forbidProofDeps"]:
        require(dep not in pin["proofDeps"], f"forbidden proofDep: {dep}")
    require("sorryAx" not in pin["axioms"], "sorryAx in pin")

    run_reports = []
    text_files = ["AxiomProbe.lean", "compile.log", "kernel-export.raw.log", "axiom-probe.log", "target.jsonl", "reproduction.json"]
    for run in ("official-run1", "official-run2"):
        directory = EV / run
        report_path = directory / "reproduction.json"
        require(sha(report_path) == RUN_SHA, f"{run} report hash mismatch")
        report = json.loads(report_path.read_text(encoding="utf-8"))
        require(report["ok"] and report["recordEqualsPin"] and report["noSorryAx"], f"{run} not successful")
        require(report["unit"] == ID and report["sourceCommit"] == COMMIT and report["sourceSha256"] == SOURCE_SHA, f"{run} wrong identity")
        require(report["targetRecord"] == pin, f"{run} record differs from pin")
        require(report["recordCount"] == 11 and report["axiomProbe"]["coveredCount"] == report["axiomProbe"]["declarationCount"] == 11, f"{run} incomplete export/probe")
        require(report["axiomProbe"]["targetFirst"], f"{run} probe not target-first")
        require(report["exitCodes"] == {"compile": 0, "kernelExport": 0, "axiomProbe": 0}, f"{run} exit codes")
        require(report["artifactSha256"]["targetOlean"] == OLEAN_SHA, f"{run} olean hash")
        probe_log = (directory / "axiom-probe.log").read_text(encoding="utf-8")
        require("warning:" in probe_log and "auto-generated auxiliary declaration" in probe_log and "F._proof_1" in probe_log, f"{run} expected auxiliary warning missing")
        require("warning" not in (directory / "compile.log").read_text(encoding="utf-8").lower(), f"{run} strict target compile unexpectedly warned")
        run_reports.append(report)
    require(run_reports[0]["targetRecord"] == run_reports[1]["targetRecord"] == pin, "run records not deep-equal")
    for name in text_files:
        require((EV / "official-run1" / name).read_bytes() == (EV / "official-run2" / name).read_bytes(), f"official text artifact differs: {name}")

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
        require(len(report["constructionChecks"]) == 5 and len(report["alteredStatementChecks"]) == 1, f"{run} construction inventory")
        require(report["constructionChecks"][-1] == "altered_without_div_two_distinct", f"{run} altered check missing")
        require(all(set(value) <= {"Classical.choice", "Quot.sound", "propext"} for value in report["constructionCheckAxioms"].values()), f"{run} construction axioms")
        require(report["exitCodes"]["targetForControls"] == 0 and report["exitCodes"]["counterexamples"] == 0 and report["exitCodes"]["constructionProbe"] == 0, f"{run} positive control exits")
        require(report["exitCodes"]["sorryControl"] != 0 and report["exitCodes"]["brokenTarget"] != 0, f"{run} negative control exits")
        require(report["artifactSha256"]["targetForControlsOlean"] == OLEAN_SHA, f"{run} control target olean differs")
        control_reports.append(report)
    control_files = sorted(path.name for path in (EV / "official-control-run1").iterdir() if path.is_file())
    for name in control_files:
        require((EV / "official-control-run1" / name).read_bytes() == (EV / "official-control-run2" / name).read_bytes(), f"control artifact differs: {name}")

    # Exactly two revision-bound snapshots: introduction and current HEAD.
    (EV / "history").mkdir(parents=True, exist_ok=True)
    log = git("log", "--all", "--format=%H", "--", SOURCE_REL)
    require(log.returncode == 0 and log.stdout.splitlines() == [INTRO], "target path history is not exactly the pinned introduction")
    tracked = git("ls-files", "*E067B2A3Radial.lean")
    require(tracked.returncode == 0 and tracked.stdout.splitlines() == [SOURCE_REL], "tracked target copy inventory changed")
    history_results = []
    for commit, label, relation in ((INTRO, "16568c2", "exact_target_path_introduced"), (COMMIT, "HEAD", "exact_target_path_head")):
        shown = subprocess.run(["git", "-C", str(REPO), "show", f"{commit}:{SOURCE_REL}"], capture_output=True, check=False)
        require(shown.returncode == 0 and hashlib.sha256(shown.stdout).hexdigest() == SOURCE_SHA, f"history source mismatch: {label}")
        snapshot = EV / "history" / f"{label}.E067B2A3Radial.lean"
        snapshot.write_bytes(shown.stdout)
        require(shown.stdout.splitlines(keepends=True)[13] == target_bytes, f"history target line mismatch: {label}")
        history_results.append({"commit": commit, "path": SOURCE_REL, "pathRelation": relation,
                                "snapshot": artifact(snapshot), "sourceSha256": SOURCE_SHA,
                                "targetLineByteIdentical": True})

    # Qualified consumer scan: raw unqualified `a4` hits are not enough.
    qualified = git("grep", "-n", "E067B2A3Radial.a4", "HEAD", "--", "*.lean", f":(exclude){SOURCE_REL}")
    require(qualified.returncode in (0, 1), "qualified consumer grep failed")
    qualified_lines = qualified.stdout.splitlines()
    require(not qualified_lines, "unexpected external fully-qualified a4 consumer")
    module_refs = git("grep", "-n", "E067B2A3Radial", "HEAD", "--", "*.lean", f":(exclude){SOURCE_REL}")
    require(module_refs.returncode in (0, 1), "module reference grep failed")
    module_lines = module_refs.stdout.splitlines()
    expected_check = "eigen/ssz/ergaenzungen/operatoren/eecd7b34b3b4/CheckRadial.lean"
    require(len(module_lines) == 2 and all(expected_check in line for line in module_lines), "module consumer inventory changed")
    check_text = (REPO / expected_check).read_text(encoding="utf-8")
    require("import E067B2A3Radial" in check_text and "open E067B2A3Radial" in check_text and "a4" not in check_text, "CheckRadial relationship changed")
    internal_lines = [f"{SOURCE_REL}:16", f"{SOURCE_REL}:21"]
    require("a4 f h φ r" in source_lines[15].decode("utf-8") and "unfold a3 a1 a4" in source_lines[20].decode("utf-8"), "internal consumers changed")

    # Sister exports are comparison evidence only, never a substitute for the new runs.
    sister_paths = [
        ROOT / "data/proof-atlas/evidence/a1_radial_replay_91657a9/kernel-export-full.jsonl",
        ROOT / "data/proof-atlas/evidence/a3_radial_replay_91657a9/kernel-export-full.jsonl",
        ROOT / "data/proof-atlas/evidence/a3_eq_closed_radial_replay_b5b44c4/kernel-export-full.jsonl",
    ]
    sisters = []
    for path in sister_paths:
        matches = [record for record in records(path) if record.get("name") == NAME]
        require(len(matches) == 1 and matches[0] == pin, f"sister record mismatch: {path}")
        sisters.append({"comparison": artifact(path), "recordDeepEqualToNewPin": True,
                        "role": "SISTER_EVIDENCE_ONLY_NOT_OFFICIAL_RUN_OR_NANODA_RECEIPT"})

    now = dt.datetime.now(dt.timezone.utc).isoformat()
    runs_summary = [{"run": run, "rawLog": artifact(EV / run / "kernel-export.raw.log"),
                     "reproduction": artifact(EV / run / "reproduction.json"),
                     "compileLog": artifact(EV / run / "compile.log"),
                     "axiomProbeLog": artifact(EV / run / "axiom-probe.log"),
                     "targetPin": artifact(EV / run / "target.jsonl")}
                    for run in ("official-run1", "official-run2")]
    controls_summary = [{"run": run, "reproduction": artifact(EV / run / "reproduction.json")}
                        for run in ("official-control-run1", "official-control-run2")]
    source_record = {
        "schemaVersion": 1, "unit": ID, "declaration": NAME,
        "sourceCommit": COMMIT, "repoHeadAtLastValidationTime": head,
        "sourcePath": SOURCE_REL, "sourceSha256": SOURCE_SHA, "sourceBytes": len(source_bytes),
        "declarationLines": "14", "targetLineBytes": len(target_bytes), "targetLineSha256": target_sha,
        "record": {"name": pin["name"], "module": pin["module"], "kind": pin["kind"],
                   "typeDepCount": 1, "proofDepCount": 14, "axioms": pin["axioms"],
                   "elaboratedType": pin["elaboratedType"]},
        "pin": artifact(PIN), "fixedInputs": artifact(EV / "reproduction-inputs.json"),
        "reproductionScript": artifact(TARGET_SCRIPT), "runs": runs_summary,
        "recordsDeepEqual": True, "officialTextArtifactsByteIdentical": text_files,
        "targetOleanSha256BothRuns": OLEAN_SHA, "leanVersion": run_reports[0]["leanVersion"],
        "mathlibRevision": inputs["packageRevisions"]["mathlib"], "packageRevisions": inputs["packageRevisions"],
        "warningScope": {"strictWholeFileCompileWarningAsError": True, "strictCompileWarnings": 0,
                         "axiomProbeWarningAsError": False, "expectedAuxiliaryDeclarationWarning": True,
                         "warningDeclaration": "E067B2A3Radial.F._proof_1",
                         "note": "Probe covers the auto-generated helper without warningAsError; its auxLemma instability warning is preserved and disclosed. The separate whole-file target compile is warning-free under warningAsError=true."},
        "negativeControls": {"fixedInputs": artifact(EV / "negative-controls/reproduction-inputs.json"),
                             "script": artifact(CONTROL_SCRIPT), "runs": controls_summary,
                             "artifactsByteIdentical": control_files,
                             "constructionChecks": control_reports[0]["constructionChecks"],
                             "alteredStatementChecks": control_reports[0]["alteredStatementChecks"],
                             "counterexamplesToDefinitionClaimed": False,
                             "injectedAxiomDetectedAndRejected": True, "sorryStrictCompileRejected": True,
                             "selfReferentialDefinitionMutationStrictCompileRejected": True,
                             "controlRevision": 2},
        "preexistingEvidence": sisters,
        "preexistingEvidenceNote": "Drei Sister-Exporte enthalten deep-gleiche a4-Records. Sie sind nur Vergleichsevidenz und ersetzen weder die neuen offiziellen Läufe noch einen deklarationsspezifischen Nanoda-Replay.",
        "consumerScan": {"scope": "git grep am getrackten Lean-Bestand von HEAD; qualifizierte Namen und Modulimporte getrennt von rohen unqualifizierten a4-Treffern",
                         "externalFullyQualifiedA4References": qualified_lines,
                         "moduleReferenceLines": module_lines,
                         "moduleImportOrOpenFound": True, "directExternalA4ReferenceFound": False,
                         "internalConsumerLines": internal_lines,
                         "internalConsumers": ["E067B2A3Radial.a3 (Zeile 16)", "E067B2A3Radial.a3_eq_closed (unfold in Zeile 21)"],
                         "note": "CheckRadial.lean importiert/öffnet das Modul, enthält aber kein a4. Andere unqualifizierte a4-Deklarationen in anderen Namespaces sind keine Consumer dieser Deklaration. Kein Anspruch über externe Repositories oder sämtliche Historie."},
        "evidenceStatus": "FRESH_TWO_OFFICIAL_LEAN_COMPILES_KERNEL_EXPORT_AND_AXIOM_PROBES_PLUS_TWO_CONTROL_RUNS",
        "scope": "Nur a4-d8afd8733f / E067B2A3Radial.a4 als noncomputable def. Zwei frische Coordinator-Prozesse mit identischen Artefakten und zwei Kontrollläufe; kein unabhängiger Nanoda-Kernel, keine externe Drittprüfung, kein Gesamt-Repository-Build. Die Definition beweist keine physikalische Clock-Auswahl, Ableitung, P5-Numerik, RH-, M1/T09- oder SSZ-Aussage. Real.sqrt ist in Lean total; negative Radikanden werden nicht als physikalischer Definitionsbereich ausgegeben. Keine Übertragbarkeit auf TotDeriv.a4 oder andere Kopien-IDs.",
        "failedAttempts": [
            {"path": "data/proof-atlas/evidence/a4_radial_d8afd8733f_0bf3722/preliminary-control-validation/counterexamples-compile.log",
             "reason": "Erster preliminary Kontrollversuch: negative-radicand-Hilfslemma nach norm_num nicht mehr syntactisch passend; ungelöstes sqrt(-1)-Ziel. Quelle korrigiert, erfolgreicher Stand in preliminary-control-validation-02; kein offizieller Lauf."},
            {"path": "data/proof-atlas/evidence/a4_radial_d8afd8733f_0bf3722/preliminary-pin-creation/reproduction.json",
             "reason": "Erster Freeze-Versuch stoppte an Assertion: kompakte Notiz nannte 13 proofDeps, frischer Record hat tatsächlich 14; preliminary-Platzhalter kind=theorem wurde ebenfalls vor offizielle Läufen auf def und exakten Typ korrigiert. Kein offizieller Lauf mit falschen Erwartungen."}
        ],
        "createdAt": now,
    }
    (EV / "source-record.json").write_text(json.dumps(source_record, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    history = {"schemaVersion": 1, "unit": ID, "declaration": NAME, "lineRange": "14",
               "targetLineBytes": len(target_bytes), "targetLineSha256": target_sha,
               "method": "Git show aus Einführung 16568c2 und HEAD 0bf3722 am exakten Zielpfad; volle Datei und Zielzeile byte-weise geprüft. Coordinator-Evidenz, keine unabhängige Drittprüfung.",
               "results": history_results,
               "scope": "Genau eine getrackte Zieldatei und genau ein die Datei verändernder Commit in --all. Zwei byte-identische Snapshots; keine nicht kompilierte historische Fassung und keine allgemeine Versionsunabhängigkeit über andere Pfade/Repositories behauptet.",
               "createdAt": now}
    (EV / "history-verification.json").write_text(json.dumps(history, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("RADIAL_A4_EVIDENCE_SUMMARY_OK", ID)
    print("SOURCE_RECORD_SHA256", sha(EV / "source-record.json"))
    print("HISTORY_SHA256", sha(EV / "history-verification.json"))
    print("TARGET_LINE_SHA256", target_sha)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
