#!/usr/bin/env python3
import json
import subprocess
import tempfile
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_proof_atlas as atlas
from check_source_coverage import compare_declarations, compare_modules


class RevisionDiscoveryTest(unittest.TestCase):
    def test_numbered_revisions_including_local_deletions(self):
        from build_proof_atlas import own_source_roots
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            subprocess.run(["git", "init", "-q", tmp], check=True)
            tracked = repo / "docs/rh-green-v8/Proof.lean"
            tracked.parent.mkdir(parents=True)
            tracked.touch()
            subprocess.run(["git", "add", "docs"], cwd=repo, check=True)
            subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                            "commit", "-qm", "test"], cwd=repo, check=True)
            tracked.unlink()
            tracked.parent.rmdir()
            (repo / "docs/rh-green-v12").mkdir()
            (repo / "docs/rh-green-v12-backup").mkdir()
            for name in ("ssz-v28", "rh-green-v11-b13", "regime-bridge"):
                (repo / "docs" / name).mkdir()
            roots = own_source_roots(repo)
            self.assertIn("docs/regime-bridge", roots)
            self.assertIn("docs/ssz-v28", roots)
            self.assertIn("docs/rh-green-v11-b13", roots)
            self.assertIn("docs/rh-green-v8", roots)
            self.assertIn("docs/rh-green-v12", roots)
            self.assertNotIn("docs/rh-green-v12-backup", roots)


def declaration(did, **overrides):
    item = {
        "id": did, "name": did, "fullName": did, "kind": "theorem",
        "domain": "rh", "file": "eigen/A.lean", "line": 1,
        "sha256": "a" * 16, "fullSourceSha256": "a" * 64,
        "status": "INDEXED", "deps": [], "commit": "old", "url": "old-url",
    }
    item.update(overrides)
    return item


def module(path, **overrides):
    item = {"file": path, "stem": Path(path).stem, "domain": "rh", "status": "INDEXED",
            "sha256": "a" * 16, "fullSourceSha256": "a" * 64, "declarations": 1}
    item.update(overrides)
    return item


class SourceCoverageCompareTest(unittest.TestCase):
    def test_commit_and_url_only_changes_are_not_content_drift(self):
        old = {"a": declaration("a")}
        new = {"a": declaration("a", commit="new", url="new-url")}
        result = compare_declarations(old, new)
        self.assertEqual(result["changedExistingCount"], 0)
        self.assertEqual(result["addedCount"], 0)

    def test_added_theorem_id_is_listed_individually(self):
        result = compare_declarations({}, {"b": declaration("b")})
        self.assertEqual(result["addedDeclarationIds"], ["b"])
        self.assertEqual(result["addedTheoremLemmaIds"], ["b"])

    def test_removed_and_changed_declarations_are_fail_closed_visible(self):
        old = {"a": declaration("a"), "b": declaration("b")}
        new = {"a": declaration("a", line=2)}
        result = compare_declarations(old, new)
        self.assertEqual(result["removedDeclarationIds"], ["b"])
        self.assertEqual(result["changedExistingCount"], 1)
        self.assertIn("line", result["changedExistingDeclarations"][0]["fields"])

    def test_dependency_change_is_content_drift(self):
        result = compare_declarations({"a": declaration("a")}, {"a": declaration("a", deps=["b"])})
        self.assertEqual(result["changedExistingCount"], 1)
        self.assertIn("deps", result["changedExistingDeclarations"][0]["fields"])

    def test_added_module_contains_its_declaration_ids(self):
        declarations = compare_declarations({}, {"b": declaration("b", file="eigen/B.lean")})
        result = compare_modules({}, {"eigen/B.lean": module("eigen/B.lean")}, declarations)
        self.assertEqual(result["addedFiles"][0]["declarationIds"], ["b"])


class EvidenceLocationTest(unittest.TestCase):
    def test_regeneration_output_does_not_relocate_read_only_evidence(self):
        with (
            mock.patch.object(atlas, "PORTAL", Path("/tmp/portal")),
            mock.patch.object(atlas, "OUT", Path("/tmp/regenerated")),
        ):
            self.assertEqual(atlas.evidence_dir(), Path("/tmp/portal/data/proof-atlas"))
            self.assertNotEqual(atlas.evidence_dir(), atlas.OUT)


class PortalCoverageArtifactTest(unittest.TestCase):
    """Static deploy gates; the full browser walk lives in qa_proofs_library_page.py."""

    @classmethod
    def setUpClass(cls):
        cls.root = Path(__file__).resolve().parent.parent
        cls.atlas = cls.root / "data/proof-atlas"
        cls.manifest = json.loads((cls.atlas / "manifest.json").read_text(encoding="utf-8"))
        cls.queue = json.loads((cls.atlas / "work-queue.json").read_text(encoding="utf-8"))
        cls.coverage = json.loads((cls.atlas / "source-coverage.json").read_text(encoding="utf-8"))
        cls.html = (cls.root / "proofs.html").read_text(encoding="utf-8")

    def test_manifest_queue_and_coverage_describe_the_same_source(self):
        commit = self.manifest["commit"]
        self.assertEqual(self.queue["sourceCommit"], commit)
        self.assertEqual(self.coverage["sourceCommit"], commit)
        self.assertEqual(self.coverage["status"], "CURRENT")
        self.assertEqual(self.queue["totalDeclarations"], self.manifest["indexed"]["declarations"])
        self.assertEqual(self.coverage["declarations"]["afterCount"], self.queue["totalDeclarations"])
        self.assertEqual(self.coverage["modules"]["afterCount"], self.manifest["indexed"]["leanFiles"])

    def test_coverage_has_no_open_drift(self):
        for section in ("declarations", "modules"):
            self.assertEqual(self.coverage[section]["addedCount"], 0)
            self.assertEqual(self.coverage[section]["removedCount"], 0)
            self.assertEqual(self.coverage[section]["changedExistingCount"], 0)

    def test_library_has_no_result_cap_and_links_all_registers(self):
        self.assertNotIn("MAX_RESULTS", self.html)
        self.assertIn("items.slice(start, end)", self.html)
        for relative in ("data/proof-atlas/modules.json", "data/proof-atlas/source-coverage.json",
                         "data/proof-atlas/domains/ssz-versions.json"):
            self.assertIn(relative, self.html)
        self.assertIn('id="pl-curated-pages"', self.html)
        self.assertIn('loadJSON("data/proof-atlas/modules.json")', self.html)

    def test_readme_uses_live_registers_and_current_qa_commands(self):
        readme = (self.root / "README.md").read_text(encoding="utf-8")
        self.assertNotIn("The seven current individual pages", readme)
        self.assertIn("data/proof-atlas/source-coverage.json", readme)
        self.assertIn("scripts/check_source_coverage.py --check", readme)
        self.assertIn("scripts/qa_proofs_library_page.py", readme)


if __name__ == "__main__":
    unittest.main()
