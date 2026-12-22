#!/usr/bin/env python3
"""Fail-closed evidence summary for weighted_split-59b5a4963b.

Reads the two official fresh runs, two control runs, pinned source and Git
history. Creates no Lean evidence itself and never upgrades Coordinator checks
to Nanoda or external third-party review.
"""
from __future__ import annotations

import datetime as dt
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parent / "beweise-repo"
EV = ROOT / "data/proof-atlas/evidence/weighted_split_59b5a4963b_0bf3722"
PIN = ROOT / "data/proof-atlas/kernel-exports/weighted_split.jsonl"
ID = "weighted_split-59b5a4963b"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
SOURCE_REL = "eigen/riemann/lean-bridge/EnergyReduction.lean"
SOURCE_SHA = "eda102a09c30872785cfb20bf5484b6c8aee7e8f573d0276a31a4f62057a9333"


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


def main() -> int:
    inputs = json.loads((EV / "reproduction-inputs.json").read_text(encoding="utf-8"))
    require(inputs["officialStatus"] == "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2", "inputs not frozen")
    require(inputs["unit"] == ID and inputs["sourceCommit"] == COMMIT, "wrong unit/revision")
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    require(head == COMMIT, "source HEAD moved")
    source = REPO / SOURCE_REL
    require(sha(source) == SOURCE_SHA, "source hash mismatch")
    source_bytes = source.read_bytes()
    block = b"".join(source_bytes.splitlines(keepends=True)[33:38])
    block_sha = hashlib.sha256(block).hexdigest()

    pin_records = records(PIN)
    require(len(pin_records) == 1, "ambiguous pin")
    pin = pin_records[0]
    require(pin["name"] == "weighted_split" and pin["module"] == "EnergyReduction", "wrong pin record")
    require(pin["kind"] == "theorem" and not pin["isPrivate"] and not pin["isInternal"], "wrong pin kind/visibility")
    require(pin["axioms"] == ["Classical.choice", "Quot.sound", "propext"], "unexpected axioms")
    require(len(pin["typeDeps"]) == 25 and len(pin["proofDeps"]) == 150, "dependency counts changed")
    require(pin["elaboratedType"] == inputs["acceptance"]["elaboratedTypeExact"], "type differs from frozen input")
    require("weighted_split" not in pin["proofDeps"] and "energy_reduction" not in pin["proofDeps"], "self/sibling dependency")
    require("RiemannHypothesis" not in pin["proofDeps"] and "sorryAx" not in pin["axioms"], "forbidden dependency/axiom")

    run_reports = []
    run_records = []
    text_files = ["AxiomProbe.lean", "compile.log", "kernel-export.raw.log", "axiom-probe.log", "target.jsonl", "reproduction.json"]
    for run in ("run1", "run2"):
        directory = EV / run
        report = json.loads((directory / "reproduction.json").read_text(encoding="utf-8"))
        require(report["ok"] and report["recordEqualsPin"] and report["noSorryAx"], f"{run} not successful")
        require(report["unit"] == ID and report["sourceCommit"] == COMMIT, f"{run} wrong unit/revision")
        require(report["sourceSha256"] == SOURCE_SHA, f"{run} source hash mismatch")
        require(report["targetRecord"] == pin, f"{run} record differs from pin")
        require(report["axiomProbe"]["coveredCount"] == 2 and report["axiomProbe"]["targetFirst"], f"{run} incomplete probe")
        run_reports.append(report)
        run_records.append(report["targetRecord"])
    require(run_records[0] == run_records[1] == pin, "run records not deep-equal")
    require(run_reports[0]["artifactSha256"]["targetOlean"] == run_reports[1]["artifactSha256"]["targetOlean"],
            "olean hashes differ")
    for name in text_files:
        require((EV / "run1" / name).read_bytes() == (EV / "run2" / name).read_bytes(),
                f"official text artifact differs: {name}")

    control_reports = []
    for run in ("run1", "run2"):
        directory = EV / "negative-controls" / run
        report = json.loads((directory / "reproduction.json").read_text(encoding="utf-8"))
        require(report["ok"] and report["unit"] == ID, f"control {run} failed")
        require(report["targetPinSha256"] == sha(PIN), f"control {run} target pin mismatch")
        require(report["contamination"]["whitelistRejected"], f"control {run} contamination not rejected")
        require(report["sorryControl"]["strictCompileRejected"], f"control {run} sorry accepted")
        require(report["brokenTarget"]["strictCompileRejected"], f"control {run} mutation accepted")
        require(len(report["counterexamples"]) == 3, f"control {run} counterexample inventory mismatch")
        control_reports.append(report)
    control_files = sorted(path.name for path in (EV / "negative-controls" / "run1").iterdir() if path.is_file())
    for name in control_files:
        require((EV / "negative-controls" / "run1" / name).read_bytes()
                == (EV / "negative-controls" / "run2" / name).read_bytes(),
                f"control artifact differs: {name}")

    (EV / "history").mkdir(parents=True, exist_ok=True)
    history_specs = [
        ("44bb88e216ed42abec5b0e4a33187cc266497aec", "projekte/mathverify/Mathverify/EnergyReduction.lean", "44bb88e", "earlier_byte_identical_blob_at_build_path"),
        ("7b90f3a094611165c03202986d956c2f840e4dd2", SOURCE_REL, "7b90f3a", "exact_target_path_introduced"),
        (COMMIT, SOURCE_REL, "HEAD", "exact_target_path_head"),
    ]
    history_results = []
    for commit, path, label, relation in history_specs:
        data = subprocess.check_output(["git", "-C", str(REPO), "show", f"{commit}:{path}"])
        require(hashlib.sha256(data).hexdigest() == SOURCE_SHA, f"history source hash mismatch: {label}")
        snapshot = EV / "history" / f"{label}.EnergyReduction.lean"
        snapshot.write_bytes(data)
        snapshot_block = b"".join(data.splitlines(keepends=True)[33:38])
        require(snapshot_block == block, f"history theorem block mismatch: {label}")
        history_results.append({
            "commit": commit, "path": path, "pathRelation": relation,
            "snapshot": artifact(snapshot), "sourceSha256": hashlib.sha256(data).hexdigest(),
            "targetBlockByteIdentical": True,
        })

    def git_grep(pattern: str) -> list[str]:
        result = subprocess.run(["git", "-C", str(REPO), "grep", "-n", "-w", pattern, "HEAD", "--",
                                 "*.lean", ":(exclude)**/EnergyReduction.lean"], text=True,
                                capture_output=True, check=False)
        require(result.returncode in (0, 1), f"git grep failed: {pattern}")
        return result.stdout.splitlines()

    theorem_references = git_grep("energy_reduction") + git_grep("weighted_split")
    require(not theorem_references, "unexpected tracked Lean theorem consumer")
    module_refs = subprocess.run(["git", "-C", str(REPO), "grep", "-n", "EnergyReduction", "HEAD", "--",
                                  "*.lean", ":(exclude)**/EnergyReduction.lean"], text=True,
                                 capture_output=True, check=False)
    require(module_refs.returncode in (0, 1), "module reference grep failed")
    module_lines = module_refs.stdout.splitlines()
    require(all("EnergyReduction.lean" in line and "import " not in line for line in module_lines),
            "non-comment module reference requires review")

    historical_paths = [
        REPO / "evidence/mathverify-20261203/declarations/Mathverify.EnergyReduction.json",
        REPO / "forschung/belege/replay-20261221/typen/Mathverify__Mathverify_EnergyReduction.json",
    ]
    historical = []
    expected_human_type = "∀ {SΦ w' w : ℝ}, 0 ≤ SΦ → SΦ * w' ^ 2 + 2 * w ^ 2 = 0 → SΦ * w' ^ 2 = 0 ∧ 2 * w ^ 2 = 0"
    for path in historical_paths:
        entries = json.loads(path.read_text(encoding="utf-8"))
        target = next(entry for entry in entries if entry["name"] == "weighted_split")
        require(target["type"] == expected_human_type, f"historical type mismatch: {path}")
        require(set(target["axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
                f"historical axioms mismatch: {path}")
        historical.append({"repository": "beweise", "path": path.relative_to(REPO).as_posix(), "sha256": sha(path)})

    now = dt.datetime.now(dt.timezone.utc).isoformat()
    runs_summary = []
    for run in ("run1", "run2"):
        directory = EV / run
        runs_summary.append({
            "run": run,
            "rawLog": artifact(directory / "kernel-export.raw.log"),
            "reproduction": artifact(directory / "reproduction.json"),
            "compileLog": artifact(directory / "compile.log"),
            "axiomProbeLog": artifact(directory / "axiom-probe.log"),
            "targetPin": artifact(directory / "target.jsonl"),
        })
    controls_summary = []
    for run in ("run1", "run2"):
        directory = EV / "negative-controls" / run
        controls_summary.append({"run": run, "reproduction": artifact(directory / "reproduction.json")})

    source_record = {
        "schemaVersion": 1,
        "unit": ID,
        "declaration": "weighted_split",
        "sourceCommit": COMMIT,
        "repoHeadAtLastValidationTime": head,
        "sourcePath": SOURCE_REL,
        "sourceSha256": SOURCE_SHA,
        "sourceBytes": len(source_bytes),
        "theoremLines": "34-38",
        "theoremBlockBytes": len(block),
        "theoremBlockSha256": block_sha,
        "record": {
            "name": pin["name"], "module": pin["module"], "kind": pin["kind"],
            "typeDepCount": len(pin["typeDeps"]), "proofDepCount": len(pin["proofDeps"]),
            "axioms": pin["axioms"], "elaboratedType": pin["elaboratedType"],
        },
        "pin": artifact(PIN),
        "fixedInputs": artifact(EV / "reproduction-inputs.json"),
        "reproductionScript": artifact(ROOT / "scripts/reproduce_weighted_split_unit.py"),
        "runs": runs_summary,
        "recordsDeepEqual": True,
        "officialTextArtifactsByteIdentical": text_files,
        "targetOleanSha256BothRuns": run_reports[0]["artifactSha256"]["targetOlean"],
        "leanVersion": run_reports[0]["leanVersion"],
        "mathlibRevision": inputs["packageRevisions"]["mathlib"],
        "packageRevisions": inputs["packageRevisions"],
        "negativeControls": {
            "fixedInputs": artifact(EV / "negative-controls" / "reproduction-inputs.json"),
            "script": artifact(ROOT / "scripts/reproduce_weighted_split_negative_controls.py"),
            "runs": controls_summary,
            "artifactsByteIdentical": control_files,
            "validCounterexamplesToAlteredStatements": control_reports[0]["counterexamples"],
            "injectedAxiomDetectedAndRejected": True,
            "sorryStrictCompileRejected": True,
            "singleHypothesisMutationStrictCompileRejected": True,
            "mutationScope": "hS direction reversed; rejection of the original positivity proof, not a counterexample to the mutated statement",
            "controlRevision": 2,
        },
        "preexistingEvidence": historical,
        "preexistingEvidenceNote": "Historische Typen verwenden ein anderes Pretty-Format als der Kernel-Normalform-String; nur der ausdrücklich geprüfte menschliche Typ und die Axiommenge werden verglichen, nicht String-Gleichheit mit dem neuen Export.",
        "consumerScan": {
            "scope": "git grep am getrackten Lean-Bestand von HEAD; EnergyReduction.lean-Dateien für Deklarationssuchen ausgeschlossen",
            "theoremReferencesOutsideEnergyReductionFiles": theorem_references,
            "moduleReferenceLines": module_lines,
            "formalConsumerOrImportFound": False,
            "note": "Vier LyapunovEntries-Fassungen erwähnen EnergyReduction.lean nur im Kommentar als Hypothesen-Schnittstelle. Keine allgemeine Aussage über externe Repositories oder sämtliche Historie.",
        },
        "evidenceStatus": "FRESH_TWO_OFFICIAL_LEAN_COMPILES_KERNEL_EXPORT_AND_AXIOM_PROBES_PLUS_TWO_CONTROL_RUNS",
        "scope": "Nur weighted_split-59b5a4963b und die byte-identische Build-Kopie. Zwei frische Coordinator-Prozesse mit identischen Artefakten; kein unabhängiger Nanoda-Kernel, keine externe Drittprüfung, kein Gesamt-Repository-Build. hS/hcoef und jegliche Analysis bleiben Voraussetzungen beziehungsweise offen. Das Theorem konkludiert nur die beiden Termgleichungen, nicht direkt w=0. Kein RH-, M1/T09- oder SSZ-Abschluss und keine Übertragbarkeit auf andere Kopien-IDs.",
        "failedAttempts": [
            {"path": "data/proof-atlas/evidence/weighted_split_59b5a4963b_0bf3722/preliminary-pin-creation", "reason": "elaborated-type substring expectation too broad; preserved before successful preliminary run"},
            {"path": "data/proof-atlas/evidence/weighted_split_59b5a4963b_0bf3722/failed-run1-input-not-frozen", "reason": "official-status freeze had not completed because the expected proofDep count was corrected from 149 to the observed 150; not official evidence"},
            {"path": "data/proof-atlas/evidence/weighted_split_59b5a4963b_0bf3722/negative-controls/failed-run1-coefficient-mutation-still-compiles", "reason": "hcoef coefficient 2->3 still compiles and is provable; control replaced in revision 2 by reversing hS"}
        ],
        "createdAt": now,
    }
    (EV / "source-record.json").write_text(json.dumps(source_record, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    history = {
        "schemaVersion": 1, "unit": ID, "declaration": "weighted_split", "lineRange": "34-38",
        "theoremBlockBytes": len(block), "theoremBlockSha256": block_sha,
        "method": "Git show aus drei festgelegten Commit-Pfad-Paaren; Snapshots und Theoremblöcke byte-weise gegen HEAD geprüft. Coordinator-Evidenz, keine unabhängige Drittprüfung.",
        "results": history_results,
        "scope": "Drei byte-identische Snapshots an zwei Pfaden. Keine allgemeine Versionsunabhängigkeit, keine anderen historischen EnergieReduction-Fassungen mit abweichenden Bytes und kein Abschluss anderer Kopien-IDs.",
        "createdAt": now,
    }
    (EV / "history-verification.json").write_text(json.dumps(history, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("WEIGHTED_SPLIT_EVIDENCE_SUMMARY_OK", ID)
    print("SOURCE_RECORD_SHA256", sha(EV / "source-record.json"))
    print("HISTORY_SHA256", sha(EV / "history-verification.json"))
    print("THEOREM_BLOCK_SHA256", block_sha)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
