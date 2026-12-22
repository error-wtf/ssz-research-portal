#!/usr/bin/env python3
"""Validate and refresh hashes for the curated a4-2ec5c2e4eb record.

This builder deliberately does not regenerate scientific text.  It preserves the
individual curation, its scoped derivation verdict, integrity audit and public
evidence.  It fails closed on source, page, receipt, pin, reproduction, review,
or gold-set mismatches.  Stale public evidence must be refreshed explicitly
after a real HTTP check; this script never marks a page publicly reachable.
"""
from __future__ import annotations

import argparse
import hashlib
import html
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parent / "beweise-repo"
sys.path.insert(0, str(ROOT / "scripts"))
from proof_queue_evidence import integrity_audit_evidence  # noqa: E402

UNIT = "a4-2ec5c2e4eb"
FULL_NAME = "TotDeriv.a4"
SOURCE_REL = "projekte/mathverify/Mathverify/E067B2A3Derivative.lean"
EIGEN_REL = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
KORREKTUR_REL = "forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean"
FULL_HASH = "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a"
PREFIX_HASH = "3195a7bce959c8f5"
SOURCE_COMMIT = "b5b44c41028742449ac9ce5bdf80b3219718f2b6"
SIGNATURE = "noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2"
PAGE_REL = "proofs/totderiv-a4.html"
PAGE_SHA = "5ac8084a386289e18e8559b94eacafe4849674d186fd7e6ae02feb89a107fa87"
KERNEL_REL = "data/proof-atlas/kernel-exports/totderiv_a4.jsonl"
KERNEL_SHA = "be871493d6784e86a6928d3881e3fd3a3bf0bc6ef24f4d97b025bd54e677a729"
EVIDENCE_REL = "data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4"
RECEIPT_REL = f"{EVIDENCE_REL}/receipt.json"
RECEIPT_SHA = "09d2e6cee65b349fcda59d194471066f7ef3f51a941851f4c1e183d683a944e3"
REVIEW_REL = "data/proof-atlas/review/totderiv-a4-projekte.md"
GOLD_REL = "data/proof-atlas/review/totderiv-a4-projekte-principles.csv"
GOLD_SHA = "ab54e3ef1c9fc8e41c9ea92812514da3a9bc3ef7cf2e327dd55d1a9406bd5458"
REPRO_REL = f"{EVIDENCE_REL}/reproduction/reproduction.json"
REPRO_SHA = "7e7f4ec5ac0134442a5b208122fdd120f497f17876bd0a0a315e11cb61c6f7d6"
INPUTS_REL = f"{EVIDENCE_REL}/reproduction-inputs.json"
INPUTS_SHA = "797ce686c04af84613f32becc8c4664e564c997e1e4abed3d62729b15f4ee51f"
ADDENDUM_REL = f"{EVIDENCE_REL}/integrity-addendum.json"
ADDENDUM_SHA = "e442d9c5d48e302f8085f37531c385775eb215985dfb06bcc9aca0c386f71bec"
EXCERPT_REL = f"{EVIDENCE_REL}/minimal-excerpt-E067B2A3Derivative.lean"
EXCERPT_SHA = "3be697dc6976ebcc9b4d17086f2958a6df63d7523136111a030c5e952c610a45"
PROBE_REL = f"{EVIDENCE_REL}/AxiomProbeA4Excerpt.lean"
PROBE_SHA = "9674451afc651ae5de3c4be30e99fbf4e20fdf737b2338192dc3c883bc89a488"
SCRIPT_REL = "scripts/reproduce_a4_projekte_excerpt.py"
SCRIPT_SHA = "fadebeda5882de5a10a9b3e6c10c83cb11a0689d0d838c79e2224a566a5464c9"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def find_decl(obj: object, unit: str) -> dict | None:
    if isinstance(obj, dict):
        if obj.get("id") == unit:
            return obj
        for value in obj.values():
            found = find_decl(value, unit)
            if found:
                return found
    elif isinstance(obj, list):
        for value in obj:
            found = find_decl(value, unit)
            if found:
                return found
    return None


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", default=f"data/proof-atlas/curation/{UNIT}.json")
    args = parser.parse_args()
    out = ROOT / args.out
    require(out.is_file(), "existing individual curation required; no generic record generation")
    record = json.loads(out.read_text(encoding="utf-8"))
    require(record.get("id") == UNIT and record.get("fullName") == FULL_NAME, "wrong curation unit")

    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    source = REPO / SOURCE_REL
    source_bytes = source.read_bytes()
    require(sha(source) == FULL_HASH, "source hash mismatch")
    require((REPO / EIGEN_REL).read_bytes() == source_bytes, "eigen/ssz source differs")
    lines = source_bytes.decode("utf-8").splitlines()
    require(len(lines) == 197 and lines[99] == SIGNATURE, "source lines or signature mismatch")
    declaration_sha = hashlib.sha256(lines[99].encode("utf-8")).hexdigest()
    correction_lines = (REPO / KORREKTUR_REL).read_text(encoding="utf-8").splitlines()
    require(hashlib.sha256(correction_lines[98].encode("utf-8")).hexdigest() == declaration_sha,
            "declaration line differs in correction")
    for rel in (SOURCE_REL, EIGEN_REL, KORREKTUR_REL):
        subprocess.check_call(["git", "-C", str(REPO), "diff", "--quiet",
                               "0fd9dfba906a5c796c24536cd3315a7c5f7f4c6c", head, "--", rel])

    domain = json.loads((ROOT / "data/proof-atlas/domains/mathverify.json").read_text(encoding="utf-8"))
    declaration = find_decl(domain, UNIT)
    require(declaration is not None, "declaration missing from domain index")
    require(declaration["file"] == SOURCE_REL and declaration["line"] == 100, "declaration location mismatch")
    require(declaration["fullName"] == FULL_NAME and declaration["kind"] == "def", "declaration identity mismatch")
    require(declaration["sha256"] == PREFIX_HASH and declaration["fullSourceSha256"] == FULL_HASH,
            "declaration hash mismatch")
    require(record["sourceHash"] == PREFIX_HASH and record["fullSourceSha256"] == FULL_HASH,
            "curation source hash mismatch")
    require(record["sourceCommit"] == SOURCE_COMMIT, "queue pin mismatch")

    worker = json.loads((ROOT / "data/proof-atlas/worker-state.json").read_text(encoding="utf-8"))
    require(any(entry.get("id") == UNIT and entry.get("status") == "completed_evidence_validated"
                for entry in worker.get("history", []) if isinstance(entry, dict)),
            "completed worker history missing")

    page = ROOT / PAGE_REL
    require(sha(page) == PAGE_SHA, "page hash mismatch; review and public evidence must be refreshed")
    page_text = page.read_text(encoding="utf-8")
    for anchor in ("theorem-detail", "proof-player", "visualization", "slot-calc", "contour-svg", "prule-calc"):
        require(f'id="{anchor}"' in page_text, f"missing anchor {anchor}")
    require(page_text.count('<article class="step') == 5, "player step count mismatch")
    require(page_text.count('<p class="muted">Individuelle Definitionsseite') == 1, "duplicate header")
    require("A4-RECORDABGLEICH NACHGEWIESEN" in page_text, "precise record scope missing")
    require("GESAMTDATEI KOMPILIERT NICHT" in page_text and "sorryAx-admittiert" in page_text,
            "negative status missing")
    embedded = re.search(r'<pre id="lean-proof">(.*?)</pre>', page_text, re.DOTALL)
    require(embedded is not None and html.unescape(embedded.group(1)) == source_bytes.decode("utf-8"),
            "embedded source is not byte-exact")

    receipt_path = ROOT / RECEIPT_REL
    require(sha(receipt_path) == RECEIPT_SHA, "historical receipt changed")
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    whole = receipt["wholeFileStatus"]["freshCompileAttempt"]
    require(whole["exitCode"] == 1 and whole["errorCount"] == 9, "whole-file status mismatch")
    require(whole["errorLineNumbers"] == [78, 80, 88, 116, 128, 131, 151, 168, 186],
            "whole-file error lines mismatch")
    require(whole["errorsOnSlotDefLines"] == [], "error on slot definition line")
    excerpt = receipt["minimalExcerpt"]
    require(excerpt["exitCode"] == 0 and excerpt["recordEqualsPin"] is True, "excerpt receipt mismatch")
    require(excerpt["axiomProbe"]["noSorryAx"] is True, "sorryAx in receipt probe")
    require(set(excerpt["axiomProbe"]["axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
            "nonstandard axiom in receipt")

    pin_path = ROOT / KERNEL_REL
    require(sha(pin_path) == KERNEL_SHA, "kernel pin hash mismatch")
    pin_lines = pin_path.read_text(encoding="utf-8").splitlines()
    pin_records = [json.loads(line) for line in pin_lines if line.startswith("{")]
    require(len(pin_records) == 1 and pin_records[0] == excerpt["kernelExport"]["targetRecord"],
            "pin and excerpt record differ")
    require("value" not in pin_records[0] and "valueTerm" not in pin_records[0],
            "unexpected value-term field attribution")

    for rel, expected in ((REPRO_REL, REPRO_SHA), (INPUTS_REL, INPUTS_SHA),
                          (ADDENDUM_REL, ADDENDUM_SHA), (EXCERPT_REL, EXCERPT_SHA),
                          (PROBE_REL, PROBE_SHA), (SCRIPT_REL, SCRIPT_SHA), (GOLD_REL, GOLD_SHA)):
        require(sha(ROOT / rel) == expected, f"artifact hash mismatch: {rel}")
    reproduction = json.loads((ROOT / REPRO_REL).read_text(encoding="utf-8"))
    require(reproduction["ok"] is True and reproduction["recordEqualsPin"] is True,
            "reproduction did not pass")
    require(reproduction["exitCodes"] == {"compile": 0, "kernelExport": 0, "axiomProbe": 0},
            "reproduction exit codes mismatch")
    require(reproduction["noSorryAx"] is True, "reproduction sorryAx")
    inputs = json.loads((ROOT / INPUTS_REL).read_text(encoding="utf-8"))
    generated: list[str] = []
    for start, end in inputs["source"]["excerptRanges"]:
        generated.extend(lines[start - 1:end])
    require((ROOT / EXCERPT_REL).read_text(encoding="utf-8") == "\n".join(generated) + "\n",
            "versioned excerpt does not regenerate from source")

    require(record.get("derivationVerifiedScope"), "missing scoped derivation verdict")
    require(record.get("review", {}).get("schemaVersion") == 2, "review schema 2 required")
    require(len(record.get("derivation", [])) == 4, "product-rule context must stay outside verified derivation")
    integrity = integrity_audit_evidence(ROOT, record)
    require(integrity["ok"], f"integrity audit failed: {integrity['errors']}")
    public = record.get("publicEvidence")
    if public is not None:
        require(public.get("contentSha256") == PAGE_SHA,
                "stale public evidence; perform and record a fresh HTTP check first")

    record.setdefault("repoHeadAtIntegrityAuditTime", head)
    record["repoHeadAtLastValidationTime"] = head
    record["kernelEvidence"]["sha256"] = sha(pin_path)
    record["replayEvidence"]["sha256"] = sha(receipt_path)
    record["reproductionEvidence"] = {
        "report": {"path": REPRO_REL, "sha256": sha(ROOT / REPRO_REL)},
        "script": {"path": SCRIPT_REL, "sha256": sha(ROOT / SCRIPT_REL)},
        "inputs": {"path": INPUTS_REL, "sha256": sha(ROOT / INPUTS_REL)},
        "excerptSource": {"path": EXCERPT_REL, "sha256": sha(ROOT / EXCERPT_REL)},
        "probeSource": {"path": PROBE_REL, "sha256": sha(ROOT / PROBE_REL)},
        "addendum": {"path": ADDENDUM_REL, "sha256": sha(ROOT / ADDENDUM_REL)},
        "result": record["reproductionEvidence"]["result"],
    }
    out.write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("CURATION_VALIDATED", UNIT)
    print("RECORD_SHA256", sha(out))
    print("PAGE_SHA256", PAGE_SHA)
    print("REPRODUCTION_SHA256", REPRO_SHA)
    print("INTEGRITY_AUDIT_OK", integrity["basis"])
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        print(f"CURATION_VALIDATION_FAILED {error}", file=sys.stderr)
        sys.exit(1)
