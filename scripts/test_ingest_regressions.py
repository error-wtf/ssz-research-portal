#!/usr/bin/env python3
"""Focused regressions for atomic, serialized and fail-closed atlas ingest."""
import json
import os
from pathlib import Path
import sys
import tempfile
import threading
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import ingest_kernel_and_run_worker as worker


class IngestRegressionTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.atlas = self.root / "data" / "proof-atlas"
        self.domains = self.atlas / "domains"
        self.exports = self.atlas / "kernel-exports"
        self.players = self.atlas / "players"
        self.curation = self.atlas / "curation"
        for directory in (self.domains, self.exports, self.players, self.curation):
            directory.mkdir(parents=True, exist_ok=True)
        (self.atlas / "manifest.json").write_text(
            json.dumps({"commit": "0123456789abcdef"}), encoding="utf-8"
        )
        self.repo = self.root / "repo"
        self.repo.mkdir()
        (self.repo / "A.lean").write_text(
            "theorem foo : True := by\n  trivial\n", encoding="utf-8"
        )
        self.full_hash = "abc123" + "0" * 58
        self.declaration = {
            "id": "fixture-foo",
            "name": "foo",
            "fullName": "Fixture.foo",
            "kind": "theorem",
            "domain": "rh",
            "file": "A.lean",
            "line": 1,
            "signature": "True",
            "status": "INDEXED",
            "sha256": "abc123",
            "fullSourceSha256": self.full_hash,
            "url": "https://example.invalid/A.lean#L1",
            "deps": [],
        }
        self.write_domain({"items": [self.declaration]})
        self.patcher = mock.patch.multiple(
            worker,
            ROOT=self.root,
            ATLAS_DIR=self.atlas,
            DOMAINS_DIR=self.domains,
            EXPORTS_DIR=self.exports,
            PLAYERS_DIR=self.players,
            QUEUE_ITEMS_PATH=self.atlas / "queue-items.json",
            WORK_QUEUE_PATH=self.atlas / "work-queue.json",
            WORKER_STATE_PATH=self.atlas / "worker-state.json",
            BEWEISE_REPO=self.repo,
        )
        self.patcher.start()

    def tearDown(self):
        self.patcher.stop()
        self.tmp.cleanup()

    def write_domain(self, payload):
        (self.domains / "rh.json").write_text(json.dumps(payload), encoding="utf-8")

    def queue(self):
        return json.loads((self.atlas / "queue-items.json").read_text(encoding="utf-8"))

    def test_list_shaped_domain_payload_ingests(self):
        self.write_domain([self.declaration])
        worker.main()
        self.assertEqual(self.queue()["count"], 1)
        self.assertEqual(self.queue()["items"][0]["id"], "fixture-foo")
        player_data = json.loads((self.players / "rh.json").read_text(encoding="utf-8"))
        self.assertIn("fixture-foo", player_data["players"])

    def test_every_ingest_output_is_atomic_on_replace_failure(self):
        targets = [
            self.atlas / "curation-index.json",
            self.players / "rh.json",
            self.atlas / "queue-items.json",
            self.atlas / "work-queue.json",
        ]
        real_replace = os.replace
        for target in targets:
            with self.subTest(target=target.relative_to(self.atlas).as_posix()):
                for path in targets:
                    path.write_text("original\n", encoding="utf-8")

                def fail_target(src, dst):
                    if Path(dst) == target:
                        raise OSError("injected replace failure")
                    return real_replace(src, dst)

                with mock.patch.object(worker.os, "replace", side_effect=fail_target):
                    with self.assertRaises(OSError, msg="output was not written via os.replace"):
                        worker.main()
                self.assertEqual(target.read_text(encoding="utf-8"), "original\n")
                self.assertEqual(list(self.atlas.rglob("*.tmp")), [])

    def test_main_is_serialized_by_the_claim_lock_without_nested_deadlock(self):
        entered = threading.Event()
        finished = threading.Event()
        errors = []
        real_load = worker.load_kernel_exports

        def signaling_load(*args, **kwargs):
            entered.set()
            return real_load(*args, **kwargs)

        def run():
            try:
                worker.main()
            except Exception as error:  # surfaced in the main test thread
                errors.append(error)
            finally:
                finished.set()

        with mock.patch.object(worker, "load_kernel_exports", side_effect=signaling_load):
            with worker._worker_lock(self.root):
                thread = threading.Thread(target=run)
                thread.start()
                blocked_while_locked = not entered.wait(0.25)
            thread.join(5)
        self.assertTrue(blocked_while_locked, "ingest entered while the claim lock was held")
        self.assertFalse(thread.is_alive(), "ingest deadlocked after the lock was released")
        self.assertTrue(finished.is_set())
        self.assertEqual(errors, [])

    def test_kernel_collision_does_not_match_file_stem_and_short_name(self):
        record = {
            "name": "Other.foo",
            "module": "A",
            "kind": "theorem",
            "elaboratedType": "True",
            "typeDeps": [],
            "proofDeps": [],
            "axioms": [],
        }
        (self.exports / "collision.jsonl").write_text(json.dumps(record) + "\n", encoding="utf-8")
        worker.main()
        item = self.queue()["items"][0]
        self.assertFalse(item["fields"]["deps_checked"])
        summary = json.loads((self.atlas / "work-queue.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["kernelExportStats"]["matchedAtlasDeclarations"], 0)
        player_data = json.loads((self.players / "rh.json").read_text(encoding="utf-8"))
        self.assertFalse(player_data["players"]["fixture-foo"]["kernelExported"])

    def test_kernel_matching_does_not_fall_back_to_declaration_short_name(self):
        declaration = dict(self.declaration)
        del declaration["fullName"]
        self.write_domain({"items": [declaration]})
        record = {
            "name": "foo",
            "module": "A",
            "kind": "theorem",
            "elaboratedType": "True",
            "typeDeps": [],
            "proofDeps": [],
            "axioms": [],
        }
        (self.exports / "short-name.jsonl").write_text(
            json.dumps(record) + "\n", encoding="utf-8"
        )
        worker.main()
        item = self.queue()["items"][0]
        self.assertFalse(item["fields"]["deps_checked"])

    def test_curation_index_stamps_worker_evaluated_review_flag(self):
        record = {
            "id": "fixture-foo",
            "fullName": "Fixture.foo",
            "sourceHash": "abc123",
            "fullSourceSha256": self.full_hash,
            "derivation": ["step"],
            "derivationVerified": True,
            "review": {"status": "verified", "reviewer": "", "evidence": "missing.md"},
        }
        (self.curation / "fixture.json").write_text(json.dumps(record), encoding="utf-8")
        worker.main()
        index = json.loads((self.atlas / "curation-index.json").read_text(encoding="utf-8"))
        entry = index["items"][0]
        self.assertFalse(entry["derivationVerified"], "raw record flag bypassed the worker review gate")
        self.assertEqual(entry["reviewStatus"], "verified")
        self.assertIsNone(entry["reviewEvidence"])


if __name__ == "__main__":
    unittest.main()
