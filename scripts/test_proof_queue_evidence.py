#!/usr/bin/env python3
import csv
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from proof_queue_evidence import (
    STATUS_FIELDS,
    INTEGRITY_PRINCIPLES,
    curation_is_current,
    declaration_hashes,
    evaluate_item,
    evidence_file,
    is_full_sha256,
    is_hex_hash,
    is_iso8601_timestamp,
    load_curation,
)


class ProofQueueEvidenceTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / "proofs").mkdir()
        self.page = self.root / "proofs" / "item.html"
        self.page.write_text(
            '<html><section id="theorem-detail"></section>'
            '<div id="proof-player"></div><div id="visualization"></div></html>',
            encoding="utf-8",
        )
        (self.root / "review.md").write_text("independent review\n", encoding="utf-8")
        self.declaration = {
            "id": "item-1",
            "name": "item",
            "kind": "theorem",
            "sha256": "abc123",
            "file": "forschung/item.lean",
            "url": "https://github.com/error-wtf/beweise/blob/abc/forschung/item.lean#L1",
            "status": "INDEXED",
        }
        self.kernel = {
            "name": "Item.item",
            "elaboratedType": "True → True",
            "typeDeps": [],
            "proofDeps": [],
            "axioms": [],
        }

    def tearDown(self):
        self.tmp.cleanup()

    def curation(self):
        return {
            "id": "item-1",
            "sourceHash": "abc123",
            "detailPage": {"path": "proofs/item.html", "anchor": "theorem-detail"},
            "proofPlayer": {"path": "proofs/item.html", "anchor": "proof-player"},
            "visualization": {"path": "proofs/item.html", "anchor": "visualization"},
            "explanation": "Declaration-specific explanation",
            "derivation": ["First step", "Second step"],
            "derivationVerified": False,
            "review": {"status": "pending", "reviewer": "", "evidence": ""},
            "publicEvidence": None,
        }

    def test_generic_item_has_no_curated_or_public_flags(self):
        result = evaluate_item(self.root, self.declaration, None, None)
        for field in (
            "detail_page", "type_verified", "explanation_present",
            "derivation_complete", "derivation_verified", "proof_player",
            "visualization", "deps_checked", "axioms_checked",
            "kernel_receipt", "publicly_reachable",
        ):
            self.assertFalse(result["flags"][field], field)
        self.assertTrue(result["flags"]["indexed"])
        self.assertTrue(result["flags"]["source_linked"])
        self.assertFalse(result["flags"]["revision_current"])
        self.assertEqual(result["fieldEvidence"]["revision_current"], "no-curation")
        self.assertFalse(result["complete"])
        self.assertIn("mathematical_curation", result["nextActions"])
        self.assertIn("lean_kernel_export", result["nextActions"])

    def test_module_doc_status_and_default_axioms_are_not_declaration_evidence(self):
        declaration = dict(self.declaration)
        declaration.update({
            "hasDoc": True,
            "docScope": "module",
            "status": "STRENG_NANODA",
            "axioms": ["propext", "Classical.choice", "Quot.sound"],
            "axiomsEvidence": None,
        })
        result = evaluate_item(self.root, declaration, None, None)
        self.assertFalse(result["flags"]["explanation_present"])
        self.assertFalse(result["flags"]["axioms_checked"])
        self.assertFalse(result["flags"]["type_verified"])
        # Module-inherited replay status never satisfies kernel_receipt.
        self.assertFalse(result["flags"]["kernel_receipt"])
        self.assertEqual(result["fieldEvidence"]["kernel_receipt"], "no-kernel-receipt")
        self.assertIn("lean_or_nanoda_replay", result["nextActions"])

    def test_declaration_compile_log_satisfies_kernel_receipt(self):
        declaration = dict(self.declaration)
        declaration["axiomsEvidence"] = "compile-log"
        declaration["axioms"] = []
        result = evaluate_item(self.root, declaration, None, None)
        self.assertTrue(result["flags"]["kernel_receipt"])
        self.assertTrue(result["flags"]["axioms_checked"])
        self.assertEqual(result["fieldEvidence"]["kernel_receipt"], "compile-log")

    def test_kernel_export_verifies_type_deps_and_axioms_only(self):
        result = evaluate_item(self.root, self.declaration, None, self.kernel)
        self.assertTrue(result["flags"]["type_verified"])
        self.assertTrue(result["flags"]["deps_checked"])
        self.assertTrue(result["flags"]["axioms_checked"])
        self.assertTrue(result["flags"]["kernel_receipt"])
        self.assertFalse(result["flags"]["proof_player"])
        self.assertFalse(result["complete"])

    def test_curation_is_current_but_review_and_http_are_still_open(self):
        result = evaluate_item(self.root, self.declaration, self.curation(), self.kernel)
        for field in (
            "detail_page", "explanation_present", "derivation_complete",
            "proof_player", "visualization", "revision_current",
        ):
            self.assertTrue(result["flags"][field], field)
        self.assertFalse(result["flags"]["derivation_verified"])
        self.assertFalse(result["flags"]["publicly_reachable"])
        self.assertIn("independent_derivation_review", result["nextActions"])
        self.assertIn("deploy_and_http_verify", result["nextActions"])

    def test_full_14_requires_review_and_matching_http_content_hash(self):
        record = self.curation()
        record["derivationVerified"] = True
        record["review"] = {
            "status": "verified",
            "reviewer": "independent-reviewer",
            "evidence": "review.md",
        }
        digest = hashlib.sha256(self.page.read_bytes()).hexdigest()
        record["publicEvidence"] = {
            "url": "https://error-wtf.github.io/ssz-research-portal/proofs/item.html",
            "httpStatus": 200,
            "checkedAt": "2026-12-21T00:00:00Z",
            "contentSha256": digest,
            "sourceHash": "abc123",
        }
        result = evaluate_item(self.root, self.declaration, record, self.kernel)
        self.assertTrue(all(result["flags"][field] for field in STATUS_FIELDS), result["flags"])
        self.assertTrue(result["complete"])
        self.assertEqual(result["fieldEvidence"]["derivation_verified"], "independent-review")
        self.assertEqual(result["fieldEvidence"]["publicly_reachable"], "http-check")

    def test_wrong_http_hash_does_not_count(self):
        record = self.curation()
        record["publicEvidence"] = {
            "url": "https://error-wtf.github.io/ssz-research-portal/proofs/item.html",
            "httpStatus": 200,
            "checkedAt": "2026-12-21T00:00:00Z",
            "contentSha256": "wrong",
            "sourceHash": "abc123",
        }
        result = evaluate_item(self.root, self.declaration, record, self.kernel)
        self.assertFalse(result["flags"]["publicly_reachable"])

    def test_stale_curation_resets_all_curated_fields(self):
        record = self.curation()
        record["sourceHash"] = "old-hash"
        result = evaluate_item(self.root, self.declaration, record, self.kernel)
        self.assertFalse(result["flags"]["revision_current"])
        for field in (
            "detail_page", "explanation_present", "derivation_complete",
            "derivation_verified", "proof_player", "visualization", "publicly_reachable",
        ):
            self.assertFalse(result["flags"][field], field)
        self.assertIn("recurate_source_revision", result["nextActions"])
        self.assertTrue(result["flags"]["type_verified"])

    def test_path_traversal_and_missing_anchor_are_rejected(self):
        self.assertIsNone(evidence_file(self.root, "../outside.html"))
        self.assertIsNone(evidence_file(self.root, {"path": "proofs/item.html", "anchor": "missing"}))

    def test_curation_loader_rejects_duplicate_ids(self):
        directory = self.root / "data" / "proof-atlas" / "curation"
        directory.mkdir(parents=True)
        record = self.curation()
        (directory / "a.json").write_text(json.dumps(record), encoding="utf-8")
        (directory / "b.json").write_text(json.dumps(record), encoding="utf-8")
        with self.assertRaises(ValueError):
            load_curation(self.root)

    def enable_integrity_schema_2(self, record):
        policy = self.root / "docs" / "SCIENTIFIC_INTEGRITY.md"
        policy.parent.mkdir()
        policy.write_text("\n".join(INTEGRITY_PRINCIPLES.values()), encoding="utf-8")
        gold = self.root / "integrity.csv"
        fields = [
            "claim-id", "article", "principle", "claim-text", "status", "severity",
            "evidence-level", "evidence-summary", "required-action", "resolution",
        ]
        with gold.open("w", encoding="utf-8", newline="") as handle:
            writer = csv.DictWriter(handle, fieldnames=fields)
            writer.writeheader()
            for cid, principle in INTEGRITY_PRINCIPLES.items():
                writer.writerow({
                    "claim-id": cid,
                    "article": "item",
                    "principle": principle,
                    "claim-text": principle + " checked",
                    "status": "JUDGMENT" if cid == "P05" else "PASS",
                    "severity": "P2",
                    "evidence-level": "L0",
                    "evidence-summary": "primary artifact",
                    "required-action": "none; not applicable to pure mathematics" if cid == "P05" else "none",
                    "resolution": "not-applicable" if cid == "P05" else "closed",
                })
        record["derivationVerified"] = True
        record["derivationVerifiedScope"] = "definition and documented status boundaries only"
        record["review"] = {
            "status": "verified",
            "schemaVersion": 2,
            "reviewer": "independent-reviewer",
            "evidence": "review.md",
        }
        record["integrityAudit"] = {
            "schemaVersion": 1,
            "status": "verified",
            "auditor": "independent-reviewer",
            "checkedAt": "2026-12-22T00:00:00Z",
            "openFindings": [],
            "policy": "docs/SCIENTIFIC_INTEGRITY.md",
            "report": "review.md",
            "goldSet": "integrity.csv",
        }
        return gold

    def rewrite_gold_row(self, gold, cid, **changes):
        rows = list(csv.DictReader(gold.read_text(encoding="utf-8").splitlines()))
        fields = list(rows[0])
        for row in rows:
            if row["claim-id"] == cid:
                row.update(changes)
        with gold.open("w", encoding="utf-8", newline="") as handle:
            writer = csv.DictWriter(handle, fieldnames=fields)
            writer.writeheader()
            writer.writerows(rows)

    def test_review_schema_2_requires_and_validates_eight_principles(self):
        record = self.curation()
        self.enable_integrity_schema_2(record)
        result = evaluate_item(self.root, self.declaration, record, self.kernel)
        self.assertTrue(result["flags"]["derivation_verified"], result["integrityAudit"])
        self.assertTrue(result["integrityAudit"]["ok"])
        self.assertEqual(result["reviewSchemaVersion"], 2)
        self.assertEqual(
            result["fieldEvidence"]["derivation_verified"],
            "independent-review+integrity-schema-2",
        )

    def test_review_schema_2_open_p1_and_L2_pass_fail_closed(self):
        record = self.curation()
        gold = self.enable_integrity_schema_2(record)
        self.rewrite_gold_row(gold, "P07", severity="P1", resolution="open")
        result = evaluate_item(self.root, self.declaration, record, self.kernel)
        self.assertFalse(result["flags"]["derivation_verified"])
        self.assertIn("open-blocking-finding-P07", result["integrityAudit"]["errors"])
        self.assertIn("scientific_integrity_audit", result["nextActions"])

        self.rewrite_gold_row(gold, "P07", severity="P2", resolution="closed")
        self.rewrite_gold_row(gold, "P01", **{"evidence-level": "L2"})
        result = evaluate_item(self.root, self.declaration, record, self.kernel)
        self.assertFalse(result["flags"]["derivation_verified"])
        self.assertIn("pass-requires-L0-or-L1-P01", result["integrityAudit"]["errors"])

    def test_review_schema_2_negative_final_verdict_and_missing_scope_fail(self):
        record = self.curation()
        gold = self.enable_integrity_schema_2(record)
        self.rewrite_gold_row(gold, "P02", status="PARTIAL", severity="P1")
        result = evaluate_item(self.root, self.declaration, record, self.kernel)
        self.assertFalse(result["flags"]["derivation_verified"])
        self.assertIn("negative-final-verdict-P02", result["integrityAudit"]["errors"])

        self.rewrite_gold_row(gold, "P02", status="PASS", severity="P2")
        del record["derivationVerifiedScope"]
        result = evaluate_item(self.root, self.declaration, record, self.kernel)
        self.assertFalse(result["flags"]["derivation_verified"])

    def test_legacy_review_is_compatible_but_not_integrity_assessed(self):
        record = self.curation()
        record["derivationVerified"] = True
        record["review"] = {
            "status": "verified",
            "reviewer": "independent-reviewer",
            "evidence": "review.md",
        }
        result = evaluate_item(self.root, self.declaration, record, self.kernel)
        self.assertTrue(result["flags"]["derivation_verified"])
        self.assertIsNone(result["integrityAudit"]["ok"])
        self.assertEqual(result["integrityAudit"]["basis"], "legacy-review-schema-1-not-integrity-assessed")


class FailClosedHashTest(unittest.TestCase):
    """Regression tests: empty/malformed hashes must never pass (fail closed)."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / "proofs").mkdir()
        self.page = self.root / "proofs" / "item.html"
        self.page.write_text('<html><section id="theorem-detail"></section></html>', encoding="utf-8")
        self.declaration = {
            "id": "item-1",
            "name": "item",
            "kind": "theorem",
            "sha256": "abc123",
            "file": "forschung/item.lean",
            "url": "https://github.com/error-wtf/beweise/blob/abc/forschung/item.lean#L1",
            "status": "INDEXED",
        }

    def tearDown(self):
        self.tmp.cleanup()

    def curation(self):
        return {
            "id": "item-1",
            "sourceHash": "abc123",
            "detailPage": {"path": "proofs/item.html", "anchor": "theorem-detail"},
            "explanation": "x",
            "derivation": ["step"],
        }

    def test_empty_declaration_hash_fails_closed(self):
        declaration = dict(self.declaration)
        declaration["sha256"] = ""
        record = self.curation()
        record["sourceHash"] = ""  # the old fail-open case: "" == ""
        self.assertFalse(curation_is_current(declaration, record))
        result = evaluate_item(self.root, declaration, record, None)
        self.assertFalse(result["flags"]["source_linked"])
        self.assertEqual(result["fieldEvidence"]["source_linked"], "missing-source-hash")
        self.assertFalse(result["flags"]["revision_current"])
        self.assertFalse(result["flags"]["detail_page"])

    def test_missing_declaration_hash_fails_closed(self):
        declaration = {k: v for k, v in self.declaration.items() if k != "sha256"}
        self.assertFalse(curation_is_current(declaration, self.curation()))
        result = evaluate_item(self.root, declaration, self.curation(), None)
        self.assertFalse(result["flags"]["source_linked"])

    def test_malformed_declaration_hash_fails_closed(self):
        declaration = dict(self.declaration)
        declaration["sha256"] = "not-a-hash!"
        self.assertFalse(curation_is_current(declaration, self.curation()))
        result = evaluate_item(self.root, declaration, self.curation(), None)
        self.assertFalse(result["flags"]["source_linked"])

    def test_empty_public_evidence_source_hash_rejected(self):
        digest = hashlib.sha256(self.page.read_bytes()).hexdigest()
        record = self.curation()
        record["publicEvidence"] = {
            "url": "https://error-wtf.github.io/ssz-research-portal/proofs/item.html",
            "httpStatus": 200,
            "checkedAt": "2026-12-21T00:00:00Z",
            "contentSha256": digest,
            "sourceHash": "",
        }
        result = evaluate_item(self.root, self.declaration, record, None)
        self.assertFalse(result["flags"]["publicly_reachable"])

    def test_malformed_public_evidence_source_hash_rejected(self):
        digest = hashlib.sha256(self.page.read_bytes()).hexdigest()
        record = self.curation()
        record["publicEvidence"] = {
            "url": "https://error-wtf.github.io/ssz-research-portal/proofs/item.html",
            "httpStatus": 200,
            "checkedAt": "2026-12-21T00:00:00Z",
            "contentSha256": digest,
            "sourceHash": "not-a-hash!",
        }
        result = evaluate_item(self.root, self.declaration, record, None)
        self.assertFalse(result["flags"]["publicly_reachable"])

    def test_full_hash_binding_end_to_end(self):
        full = "ab" * 32  # 64 hex chars, starts with prefix "abab..."
        prefix = full[:16]
        declaration = dict(self.declaration)
        declaration["sha256"] = prefix
        declaration["fullSourceSha256"] = full
        record = self.curation()
        record["sourceHash"] = prefix
        record["fullSourceSha256"] = full
        self.assertTrue(curation_is_current(declaration, record))

    def test_full_hash_mismatch_rejects_prefix_only_match(self):
        full = "ab" * 32
        prefix = full[:16]
        declaration = dict(self.declaration)
        declaration["sha256"] = prefix
        declaration["fullSourceSha256"] = full
        record = self.curation()
        record["sourceHash"] = prefix
        record["fullSourceSha256"] = "cd" * 32  # different full hash, same prefix length
        self.assertFalse(curation_is_current(declaration, record))
        # missing full hash on the record also fails when declaration has one
        record2 = self.curation()
        record2["sourceHash"] = prefix
        self.assertFalse(curation_is_current(declaration, record2))

    def test_malformed_full_hash_on_declaration_fails_closed(self):
        declaration = dict(self.declaration)
        declaration["fullSourceSha256"] = "abc123"  # not 64 hex
        _p, _f, ok = declaration_hashes(declaration)
        self.assertFalse(ok)
        self.assertFalse(curation_is_current(declaration, self.curation()))

    def test_full_hash_prefix_mismatch_fails_closed(self):
        declaration = dict(self.declaration)
        declaration["sha256"] = "abc123"
        declaration["fullSourceSha256"] = "ff" * 32  # does not start with abc123
        _p, _f, ok = declaration_hashes(declaration)
        self.assertFalse(ok)

    def test_hash_format_helpers(self):
        self.assertTrue(is_hex_hash("abc123"))
        self.assertFalse(is_hex_hash(""))
        self.assertFalse(is_hex_hash(None))
        self.assertFalse(is_hex_hash("xyz"))
        self.assertTrue(is_full_sha256("ab" * 32))
        self.assertFalse(is_full_sha256("ab" * 31))
        self.assertFalse(is_full_sha256(""))


class IsoTimestampTest(unittest.TestCase):
    def test_valid_iso8601_timestamps(self):
        self.assertTrue(is_iso8601_timestamp("2026-12-21T00:00:00Z"))
        self.assertTrue(is_iso8601_timestamp("2026-12-21T00:00:00+00:00"))
        self.assertTrue(is_iso8601_timestamp("2026-12-21T19:23:44.384228+00:00"))

    def test_invalid_timestamps_rejected(self):
        for bad in ("", "   ", "not-a-timestamp", "yesterday", "2026-13-45T99:99:99Z", None, 123):
            self.assertFalse(is_iso8601_timestamp(bad), repr(bad))

    def test_checked_at_must_be_iso8601(self):
        tmp = tempfile.TemporaryDirectory()
        root = Path(tmp.name)
        (root / "proofs").mkdir()
        page = root / "proofs" / "item.html"
        page.write_text('<html><section id="theorem-detail"></section></html>', encoding="utf-8")
        declaration = {
            "id": "item-1", "name": "item", "kind": "theorem", "sha256": "abc123",
            "file": "forschung/item.lean",
            "url": "https://github.com/error-wtf/beweise/blob/abc/forschung/item.lean#L1",
            "status": "INDEXED",
        }
        digest = hashlib.sha256(page.read_bytes()).hexdigest()
        record = {
            "id": "item-1",
            "sourceHash": "abc123",
            "detailPage": {"path": "proofs/item.html", "anchor": "theorem-detail"},
            "publicEvidence": {
                "url": "https://error-wtf.github.io/ssz-research-portal/proofs/item.html",
                "httpStatus": 200,
                "checkedAt": "recently",
                "contentSha256": digest,
                "sourceHash": "abc123",
            },
        }
        result = evaluate_item(root, declaration, record, None)
        self.assertFalse(result["flags"]["publicly_reachable"])
        record["publicEvidence"]["checkedAt"] = "2026-12-21T00:00:00Z"
        result = evaluate_item(root, declaration, record, None)
        self.assertTrue(result["flags"]["publicly_reachable"])
        tmp.cleanup()


if __name__ == "__main__":
    unittest.main()
