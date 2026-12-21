#!/usr/bin/env python3
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import ingest_kernel_and_run_worker as worker
from ingest_kernel_and_run_worker import claim_next, refresh_claim, release_claim


class WorkerClaimTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.atlas = self.root / "data" / "proof-atlas"
        self.atlas.mkdir(parents=True)
        self.items = [
            {"id": "generic", "name": "generic", "sourceHash": "a", "complete": False,
             "nextActions": ["mathematical_curation", "lean_kernel_export"]},
            {"id": "review", "name": "review", "sourceHash": "b", "complete": False,
             "nextActions": ["independent_derivation_review", "deploy_and_http_verify"]},
            {"id": "other", "name": "other", "sourceHash": "c", "complete": False,
             "nextActions": ["mathematical_curation"]},
        ]
        self.write_queue()

    def tearDown(self):
        self.tmp.cleanup()

    def write_queue(self):
        (self.atlas / "queue-items.json").write_text(
            json.dumps({"items": self.items}), encoding="utf-8"
        )

    def state(self):
        return json.loads((self.atlas / "worker-state.json").read_text(encoding="utf-8"))

    def test_claim_is_persistent_and_prioritizes_review(self):
        first = claim_next(self.root)
        self.assertEqual(first["active"]["id"], "review")
        second = claim_next(self.root)
        self.assertEqual(second["active"]["id"], "review")
        claims = [h for h in self.state()["history"] if h["status"] == "claimed"]
        self.assertEqual(len(claims), 1)

    def test_refresh_completes_only_after_validated_queue_item_is_complete(self):
        claim_next(self.root)
        self.items[1]["nextActions"] = []
        self.write_queue()
        state = refresh_claim(self.root)
        self.assertIsNotNone(state["active"])
        self.items[1]["complete"] = True
        self.write_queue()
        state = refresh_claim(self.root)
        self.assertIsNone(state["active"])
        self.assertEqual(state["history"][-1]["status"], "completed_evidence_validated")

    def test_release_records_blocker_and_selects_other_work(self):
        claim_next(self.root)
        release_claim(self.root, "test blocker")
        state = self.state()
        self.assertIsNone(state["active"])
        self.assertIn("review", state["blocked"])
        next_state = claim_next(self.root)
        self.assertEqual(next_state["active"]["id"], "generic")

    def test_refresh_clears_stale_blocker_for_completed_item_without_active_claim(self):
        claim_next(self.root)
        release_claim(self.root, "temporary deployment blocker")
        self.assertIsNone(self.state()["active"])
        self.assertIn("review", self.state()["blocked"])
        self.items[1]["complete"] = True
        self.items[1]["nextActions"] = []
        self.write_queue()
        state = refresh_claim(self.root)
        self.assertIsNone(state["active"])
        self.assertNotIn("review", state["blocked"])
        self.assertEqual(state["history"][-1]["status"], "blocker_cleared_evidence_validated")
        self.assertEqual(state["history"][-1]["id"], "review")

    def test_writes_are_atomic_and_leave_no_tmp_files(self):
        claim_next(self.root)
        state_path = self.atlas / "worker-state.json"
        self.assertTrue(state_path.exists())
        leftovers = list(self.atlas.glob("*.tmp"))
        self.assertEqual(leftovers, [], f"atomic write left temp files: {leftovers}")
        # The lock file exists but must be ignored by git (see .gitignore).
        self.assertTrue((self.atlas / ".worker-state.lock").exists())

    def test_lock_file_is_gitignored(self):
        gitignore = (Path(__file__).resolve().parent.parent / ".gitignore").read_text(encoding="utf-8")
        self.assertIn("data/proof-atlas/.worker-state.lock", gitignore)
        self.assertIn("data/proof-atlas/*.tmp", gitignore)


class ExtractLeanStepsPathTest(unittest.TestCase):
    """extract_lean_steps must reject absolute paths, .. traversal and any
    path resolving outside BEWEISE_REPO before reading generated file names."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name) / "repo"
        self.repo.mkdir()
        (self.repo / "A.lean").write_text(
            "theorem foo : True := by\n  trivial\n", encoding="utf-8"
        )
        self.outside = Path(self.tmp.name) / "outside.lean"
        self.outside.write_text("theorem secret : True := by\n  trivial\n", encoding="utf-8")
        self.old_repo = worker.BEWEISE_REPO
        worker.BEWEISE_REPO = self.repo

    def tearDown(self):
        worker.BEWEISE_REPO = self.old_repo
        self.tmp.cleanup()

    def test_valid_relative_path_is_read(self):
        mode, steps = worker.extract_lean_steps("A.lean", 1)
        self.assertNotEqual(mode, "missing")
        self.assertTrue(steps)

    def test_absolute_path_rejected(self):
        mode, steps = worker.extract_lean_steps(str(self.outside), 1)
        self.assertEqual(mode, "missing")
        self.assertEqual(steps, [])

    def test_parent_traversal_rejected(self):
        mode, steps = worker.extract_lean_steps("../outside.lean", 1)
        self.assertEqual(mode, "missing")
        self.assertEqual(steps, [])
        mode, steps = worker.extract_lean_steps("sub/../../outside.lean", 1)
        self.assertEqual(mode, "missing")
        self.assertEqual(steps, [])

    def test_backslash_path_rejected(self):
        mode, steps = worker.extract_lean_steps("..\\outside.lean", 1)
        self.assertEqual(mode, "missing")
        self.assertEqual(steps, [])

    def test_symlink_escape_rejected(self):
        link = self.repo / "link.lean"
        try:
            os.symlink(self.outside, link)
        except OSError:
            self.skipTest("symlinks not supported")
        mode, steps = worker.extract_lean_steps("link.lean", 1)
        self.assertEqual(mode, "missing")
        self.assertEqual(steps, [])

    def test_missing_file_and_bad_line_rejected(self):
        self.assertEqual(worker.extract_lean_steps("nope.lean", 1), ("missing", []))
        self.assertEqual(worker.extract_lean_steps("A.lean", 0), ("missing", []))
        self.assertEqual(worker.extract_lean_steps("A.lean", 999), ("missing", []))


if __name__ == "__main__":
    unittest.main()
