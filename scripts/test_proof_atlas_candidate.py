#!/usr/bin/env python3
"""Integration checks for the versioned full-tree lexical candidate."""
from __future__ import annotations

import hashlib
import json
import sys
import unittest
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from build_proof_atlas import stable_id  # noqa: E402

REPO = ROOT.parent / "beweise-repo"
CANDIDATE = ROOT / "data/proof-atlas/candidate-main-0bf3722"


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class CandidateArtifactTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = load(CANDIDATE / "manifest.json")
        cls.modules_payload = load(CANDIDATE / "modules.json")
        cls.modules = {item["file"]: item for item in cls.modules_payload["modules"]}
        cls.reconciliation = load(CANDIDATE / "id-reconciliation.json")
        cls.legacy = load(CANDIDATE / "legacy-id-inventory.json")
        cls.exclusions = load(CANDIDATE / "legacy-exclusions.json")
        cls.declarations = []
        for path in sorted((CANDIDATE / "domains").glob("*.json")):
            cls.declarations.extend(load(path)["items"])
        cls.by_id = {item["id"]: item for item in cls.declarations}
        quittung = load(REPO / "forschung/belege/quittung.json")
        cls.receipts = defaultdict(list)
        for record in quittung["module"]:
            if record.get("pfad") and record.get("source_sha256"):
                cls.receipts[(record["pfad"], record["source_sha256"])].append(record)

    def test_full_tree_and_research_external_separation(self):
        self.assertEqual(self.modules_payload["count"], 2463)
        self.assertEqual(self.modules_payload["researchCandidateCount"], 862)
        self.assertEqual(self.modules_payload["externalReferenceCount"], 1601)
        self.assertEqual(len(self.declarations), 8639)
        self.assertEqual(len(self.by_id), 8639)
        self.assertEqual(self.manifest["indexed"]["declarations"], 8639)
        self.assertEqual(self.manifest["repositoryCoverage"]["trackedLeanFiles"], 2463)
        for item in self.declarations:
            self.assertTrue(item["researchCandidate"])
            self.assertFalse(item["file"].startswith("third-party/"))
        for module in self.modules.values():
            if not module["researchCandidate"]:
                self.assertFalse(module["declarationItemsIncluded"])
                self.assertTrue(module["file"].startswith("third-party/"))

    def test_every_module_hash_binds_to_the_actual_tracked_source(self):
        for rel, module in self.modules.items():
            self.assertEqual(sha(REPO / rel), module["fullSourceSha256"], rel)
            self.assertEqual(module["fullSourceSha256"].startswith(module["sha256"]), True, rel)

    def test_durable_legacy_id_reconciliation_is_complete(self):
        old_ids = {item["id"] for item in self.legacy["items"]}
        candidate_ids = set(self.by_id)
        exclusion_ids = {item["legacyId"] for item in self.exclusions["items"]}
        self.assertEqual(len(old_ids), 6909)
        self.assertFalse(old_ids - candidate_ids - exclusion_ids)
        self.assertEqual(len(old_ids & candidate_ids), 6901)
        self.assertEqual(len(old_ids & exclusion_ids), 8)
        self.assertEqual(len(candidate_ids - old_ids), 1738)
        self.assertTrue(self.reconciliation["ok"])
        self.assertEqual(self.reconciliation["missingLegacyIds"], [])

    def test_all_41_original_curation_hashes_are_preserved(self):
        rows = self.reconciliation["curation"]
        self.assertEqual(len(rows), 41)
        for row in rows:
            self.assertTrue(row["candidatePresent"], row["id"])
            self.assertTrue(row["hashMatch"], row["id"])
            item = self.by_id[row["id"]]
            self.assertEqual(item["fullSourceSha256"], row["expectedFullSourceSha256"])
            self.assertEqual(sha(REPO / item["file"]), row["expectedFullSourceSha256"])

    def test_every_candidate_id_recomputes_from_its_declared_basis(self):
        for item in self.declarations:
            basis_name = item["legacyName"] if item["legacyName"] is not None else item["name"]
            self.assertEqual(stable_id(item["file"], basis_name, item["line"]), item["id"])
            self.assertEqual(item["fullSourceSha256"], self.modules[item["file"]]["fullSourceSha256"])
            self.assertEqual(sha(REPO / item["file"]), item["fullSourceSha256"])

    def test_status_requires_exact_path_and_hash_evidence(self):
        stem_only_count = 0
        for rel, module in self.modules.items():
            digest = module["fullSourceSha256"]
            receipts = self.receipts.get((rel, digest), [])
            statuses = {record["status"] for record in receipts}
            basis = module["statusBasis"]
            if basis == "exact-path-sha256-receipt":
                self.assertTrue(receipts, rel)
                self.assertIn(module["status"], statuses, rel)
            elif basis == "adjacent-compile-log-exact-source-sha256":
                self.assertFalse(receipts, rel)
                log = (REPO / rel).with_suffix(".compile.log").read_text()
                self.assertIn("ENDE 0", log, rel)
                self.assertIn(f"QUELLE {digest}", log, rel)
                self.assertEqual(module["status"], "KERNEL_AUDITED", rel)
            else:
                self.assertEqual(basis, "lexical-only-no-exact-verification-evidence", rel)
                self.assertEqual(module["status"], "INDEXED", rel)
                self.assertFalse(receipts, rel)
                self.assertFalse(module["compileLog"]["acceptedForCandidateStatus"], rel)
            if module["stemOnlyEvidenceNotTransferred"]:
                stem_only_count += 1
                self.assertNotEqual(basis, "exact-path-sha256-receipt", rel)
                self.assertIn(module["status"], {"INDEXED", "KERNEL_AUDITED"}, rel)
        self.assertEqual(stem_only_count, 111)

    def test_unclosed_historical_source_remains_visible(self):
        rel = "eigen/ssz-verwandt/spektral-und-gitter/8e18454b020a/RadialCoverCertificate.lean"
        module = self.modules[rel]
        self.assertTrue(module["lexicalMaskStatus"]["unclosedBlockComment"])
        self.assertEqual(module["declarations"], 0)
        self.assertFalse(any(item["file"] == rel for item in self.declarations))
        excluded = [item for item in self.exclusions["items"] if item["file"] == rel]
        self.assertEqual(len(excluded), 6)
        self.assertTrue(all(item["reason"] == "legacy-regex-inside-comment-or-string" for item in excluded))

    def test_endpoint_id_and_hash_survive_without_inherited_status(self):
        item = self.by_id["endpoint_c_positive-1552b4abf4"]
        self.assertEqual(item["file"], "eigen/riemann/lean-bridge/EndpointBounds.lean")
        self.assertEqual(item["line"], 18)
        self.assertEqual(item["idBasis"], "legacy-exact")
        self.assertEqual(item["statusBasis"], "lexical-only-no-exact-verification-evidence")
        self.assertEqual(sha(REPO / item["file"]), item["fullSourceSha256"])

    def test_generator_and_lexical_input_hashes_are_current(self):
        inputs = self.manifest["inputs"]
        self.assertEqual(inputs["generatorSha256"], sha(ROOT / "scripts/build_proof_atlas.py"))
        self.assertEqual(inputs["lexicalInventorySha256"], sha(ROOT / "scripts/repository_inventory.py"))


if __name__ == "__main__":
    unittest.main()
