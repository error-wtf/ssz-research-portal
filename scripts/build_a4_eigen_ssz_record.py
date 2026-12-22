#!/usr/bin/env python3
"""Fail-closed validator for the individual a4-2fa23dbcce curation record.

The script preserves the curated scientific text.  It never generates a generic
record and never marks public reachability.  It refreshes only deterministic
validation metadata and artifact hashes after asserting the primary evidence.
"""
from __future__ import annotations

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

UNIT = "a4-2fa23dbcce"
SHARED = "a4-2ec5c2e4eb"
SOURCE = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
PROJECT = "projekte/mathverify/Mathverify/E067B2A3Derivative.lean"
CORRECTION = "forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean"
FULL_HASH = "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a"
PREFIX = "3195a7bce959c8f5"
PIN = "b5b44c41028742449ac9ce5bdf80b3219718f2b6"
AUDIT_HEAD = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
PAGE = "proofs/totderiv-a4.html"
PAGE_SHA = "5ac8084a386289e18e8559b94eacafe4849674d186fd7e6ae02feb89a107fa87"
KERNEL = "data/proof-atlas/kernel-exports/totderiv_a4.jsonl"
KERNEL_SHA = "be871493d6784e86a6928d3881e3fd3a3bf0bc6ef24f4d97b025bd54e677a729"
EVIDENCE = "data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4"
RECEIPT = EVIDENCE + "/receipt.json"
RECEIPT_SHA = "09d2e6cee65b349fcda59d194471066f7ef3f51a941851f4c1e183d683a944e3"
REPRO = EVIDENCE + "/reproduction/reproduction.json"
REPRO_SHA = "7e7f4ec5ac0134442a5b208122fdd120f497f17876bd0a0a315e11cb61c6f7d6"
REVIEW = "data/proof-atlas/review/totderiv-a4-eigen-ssz.md"
REVIEW_SHA = "f58c1cae2d102447cd0d7313a41d1a6fbcf904fe348ba3654959ffd1a1b14b39"
GOLD = "data/proof-atlas/review/totderiv-a4-eigen-ssz-principles.csv"
GOLD_SHA = "cf37ab8ff0c4d7f3e2a58e45158ae349633fda4f09d0c87037c41de7e8567db3"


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
    out = ROOT / f"data/proof-atlas/curation/{UNIT}.json"
    require(out.is_file(), "individual sister curation missing")
    record = json.loads(out.read_text(encoding="utf-8"))
    require(record.get("id") == UNIT and record.get("fullName") == "TotDeriv.a4", "wrong unit")
    require(record.get("sharedWith") == SHARED, "sharedWith mismatch")
    require(record.get("sourceCommit") == PIN, "queue pin mismatch")
    require(record.get("sourceHash") == PREFIX and record.get("fullSourceSha256") == FULL_HASH,
            "source hash mismatch")

    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    source = REPO / SOURCE
    source_bytes = source.read_bytes()
    require(len(source_bytes) == 6714 and sha(source) == FULL_HASH, "eigen/ssz source mismatch")
    require((REPO / PROJECT).read_bytes() == source_bytes, "projekte source is not byte-identical")
    require(sha(REPO / PROJECT) == FULL_HASH, "projekte hash mismatch")
    lines = source_bytes.decode("utf-8").splitlines()
    require(len(lines) == 197 and lines[99] == "noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2",
            "declaration line mismatch")
    for rel in (SOURCE, PROJECT, CORRECTION):
        subprocess.check_call(["git", "-C", str(REPO), "diff", "--quiet", AUDIT_HEAD, head, "--", rel])

    domain = json.loads((ROOT / "data/proof-atlas/domains/mathverify.json").read_text(encoding="utf-8"))
    declaration = find_decl(domain, UNIT)
    require(declaration is not None, "sister declaration missing from domain index")
    require(declaration.get("file") == SOURCE and declaration.get("line") == 100, "declaration location")
    require(declaration.get("fullName") == "TotDeriv.a4" and declaration.get("kind") == "def", "identity")
    require(declaration.get("fullSourceSha256") == FULL_HASH, "domain source hash")

    worker = json.loads((ROOT / "data/proof-atlas/worker-state.json").read_text(encoding="utf-8"))
    active = (worker.get("active") or {}).get("id") == UNIT
    completed = any(entry.get("id") == UNIT and entry.get("status") == "completed_evidence_validated"
                    for entry in worker.get("history", []) if isinstance(entry, dict))
    require(active or completed, "active claim or completed worker history missing")

    page = ROOT / PAGE
    require(sha(page) == PAGE_SHA, "shared page changed; new review and public evidence required")
    page_text = page.read_text(encoding="utf-8")
    require(UNIT in page_text and SHARED in page_text and SOURCE in page_text and PROJECT in page_text,
            "shared page does not name both items and paths")
    embedded = re.search(r'<pre id="lean-proof">(.*?)</pre>', page_text, re.DOTALL)
    require(embedded is not None and html.unescape(embedded.group(1)) == source_bytes.decode("utf-8"),
            "embedded source differs")

    kernel_path = ROOT / KERNEL
    require(sha(kernel_path) == KERNEL_SHA, "kernel pin hash mismatch")
    pin_records = [json.loads(line) for line in kernel_path.read_text(encoding="utf-8").splitlines()
                   if line.startswith("{")]
    require(len(pin_records) == 1, "kernel pin record count")
    pin = pin_records[0]
    require(pin.get("name") == "TotDeriv.a4" and pin.get("kind") == "def", "kernel identity")
    require(pin.get("elaboratedType") == "Real → Real → Real" and pin.get("typeDeps") == ["Real"], "kernel type")
    require(set(pin.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"}, "axiom whitelist")
    require("value" not in pin and "valueTerm" not in pin, "value-term field misattribution")

    receipt_path = ROOT / RECEIPT
    require(sha(receipt_path) == RECEIPT_SHA, "historical receipt changed")
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    require(receipt.get("unit") == SHARED and receipt.get("sourceRel") == PROJECT,
            "receipt is not the documented projekte artifact")
    whole = receipt["wholeFileStatus"]["freshCompileAttempt"]
    require(whole.get("exitCode") == 1 and whole.get("errorCount") == 9, "whole-file status")
    require(whole.get("errorLineNumbers") == [78, 80, 88, 116, 128, 131, 151, 168, 186],
            "whole-file error lines")
    excerpt = receipt["minimalExcerpt"]
    require(excerpt.get("exitCode") == 0 and excerpt.get("recordEqualsPin") is True, "excerpt receipt")
    require(excerpt["kernelExport"]["targetRecord"] == pin, "receipt and pin records differ")
    require(excerpt["axiomProbe"].get("noSorryAx") is True, "receipt sorryAx")

    repro_path = ROOT / REPRO
    require(sha(repro_path) == REPRO_SHA, "reproduction hash mismatch")
    repro = json.loads(repro_path.read_text(encoding="utf-8"))
    require(repro.get("unit") == SHARED, "reproduction is not the shared projekte run")
    require(repro.get("ok") is True and repro.get("recordEqualsPin") is True
            and repro.get("noSorryAx") is True, "reproduction verdict")
    require(repro.get("exitCodes") == {"compile": 0, "kernelExport": 0, "axiomProbe": 0},
            "reproduction exit codes")
    transfer = record.get("integrityAudit", {}).get("transferBasis", {})
    require(transfer.get("byteIdentical") is True and transfer.get("freshEigenLeanRun") is False
            and transfer.get("sha256") == FULL_HASH and transfer.get("bytes") == 6714,
            "sister transfer basis missing or overclaimed")

    require(sha(ROOT / REVIEW) == REVIEW_SHA, "sister review changed; repeat the audit explicitly")
    require(sha(ROOT / GOLD) == GOLD_SHA, "sister gold set changed; repeat the audit explicitly")
    require(record.get("review", {}).get("schemaVersion") == 2
            and record.get("review", {}).get("status") == "verified"
            and record.get("review", {}).get("evidence") == REVIEW, "review schema/evidence")
    require(record.get("derivationVerified") is True and record.get("derivationVerifiedScope"),
            "scoped derivation verdict missing")
    require(len(record.get("derivation", [])) == 4, "derivation scope changed")
    derivation_text = "\n".join(record["derivation"])
    for name in ("deriv_a3_prule", "deriv_a3closed_explicit", "deriv_forms_consistent",
                 "div_two", "div_four", "deriv_scale_q1", "deriv_scale_q2"):
        require(name in derivation_text, f"missing precise sorryAx/helper scope: {name}")
    require("keine dateiweite Exakt-drei-Aussage" in derivation_text, "P2 wording not tightened")
    integrity = integrity_audit_evidence(ROOT, record)
    require(integrity.get("ok"), f"integrity audit failed: {integrity.get('errors')}")

    public = record.get("publicEvidence")
    if public is not None:
        require(public.get("httpStatus") == 200 and public.get("contentSha256") == PAGE_SHA,
                "stale or invalid public evidence")
        require(public.get("sourceHash") == PREFIX and public.get("sharedWith") == SHARED,
                "public evidence identity mismatch")
        require(public.get("evidenceDir", "").startswith("data/proof-atlas/qa/public-"),
                "public evidence directory missing")

    record["repoHeadAtLastValidationTime"] = head
    record["kernelEvidence"]["sha256"] = sha(kernel_path)
    record["replayEvidence"]["sha256"] = sha(receipt_path)
    record["reviewArtifacts"] = {
        "report": {"path": REVIEW, "sha256": sha(ROOT / REVIEW)},
        "goldSet": {"path": GOLD, "sha256": sha(ROOT / GOLD)},
        "integrityBasis": integrity["basis"],
    }
    record["reproductionEvidence"]["report"]["sha256"] = sha(repro_path)
    new_text = json.dumps(record, ensure_ascii=False, indent=2) + "\n"
    if out.read_text(encoding="utf-8") != new_text:
        out.write_text(new_text, encoding="utf-8")
    print("CURATION_VALIDATED", UNIT)
    print("RECORD_SHA256", sha(out))
    print("PAGE_SHA256", PAGE_SHA)
    print("BYTE_IDENTITY_OK", FULL_HASH)
    print("INTEGRITY_AUDIT_OK", integrity["basis"])
    print("PUBLIC_EVIDENCE", "pending" if public is None else "registered")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        print(f"CURATION_VALIDATION_FAILED {error}", file=sys.stderr)
        sys.exit(1)
