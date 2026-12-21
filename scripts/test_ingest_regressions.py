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

    def write_kernel(self, record):
        (self.exports / "private.jsonl").write_text(json.dumps(record) + "\n", encoding="utf-8")

    def write_curation(self, record):
        (self.curation / "fixture.json").write_text(json.dumps(record), encoding="utf-8")

    def private_fixture(self):
        declaration = dict(self.declaration, kind="def", private=True)
        name = "_private.A.0.Fixture.foo"
        record = {
            "name": name,
            "module": "A",
            "kind": "def",
            "isInternal": True,
            "isPrivate": True,
            "elaboratedType": "Real → Complex",
            "typeDeps": ["Real", "Complex"],
            "proofDeps": ["Real", "Complex"],
            "axioms": ["propext"],
        }
        return declaration, name, record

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

    def test_private_kernel_override_requires_current_exact_curation_binding(self):
        declaration, name, record = self.private_fixture()
        self.write_domain({"items": [declaration]})
        self.write_kernel(record)
        worker.main()
        self.assertFalse(self.queue()["items"][0]["fields"]["deps_checked"])
        self.write_curation({
            "id": "fixture-foo",
            "fullName": "Fixture.foo",
            "sourceHash": "abc123",
            "fullSourceSha256": self.full_hash,
            "kernelName": name,
        })
        worker.main()
        item = self.queue()["items"][0]
        self.assertTrue(item["fields"]["type_verified"])
        self.assertTrue(item["fields"]["deps_checked"])
        self.assertTrue(item["fields"]["axioms_checked"])
        self.assertTrue(item["fields"]["kernel_receipt"])
        self.assertEqual(item["kernelName"], name)
        self.assertEqual(item["kernelMatchBasis"], "curation-private-name-v1")
        summary = json.loads((self.atlas / "work-queue.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["kernelExportStats"]["matchedAtlasDeclarations"], 1)
        self.assertEqual(summary["kernelExportStats"]["constants"], 0)
        self.assertEqual(summary["kernelExportStats"]["internalConstants"], 1)
        player = json.loads((self.players / "rh.json").read_text(encoding="utf-8"))["players"]["fixture-foo"]
        self.assertTrue(player["kernelExported"])
        self.assertEqual(player["kernelMatchBasis"], "curation-private-name-v1")

    def test_private_kernel_override_is_ignored_for_stale_source_hash(self):
        declaration, name, record = self.private_fixture()
        self.write_domain({"items": [declaration]})
        self.write_kernel(record)
        self.write_curation({
            "id": "fixture-foo",
            "fullName": "Fixture.foo",
            "sourceHash": "def456",
            "fullSourceSha256": "def456" + "0" * 58,
            "kernelName": name,
        })
        worker.main()
        item = self.queue()["items"][0]
        self.assertFalse(item["fields"]["deps_checked"])
        self.assertNotIn("kernelName", item)

    def test_private_kernel_override_rejects_a_different_declaration_name(self):
        declaration, _name, record = self.private_fixture()
        other = "_private.A.0.Fixture.other"
        record["name"] = other
        self.write_domain({"items": [declaration]})
        self.write_kernel(record)
        self.write_curation({
            "id": "fixture-foo",
            "fullName": "Fixture.foo",
            "sourceHash": "abc123",
            "fullSourceSha256": self.full_hash,
            "kernelName": other,
        })
        worker.main()
        item = self.queue()["items"][0]
        self.assertFalse(item["fields"]["deps_checked"])
        self.assertEqual(item["kernelMatchBasis"], "private-override-rejected")
        self.assertNotIn("kernelName", item)
        self.assertEqual(item["rejectedKernelName"], other)

    def test_duplicate_internal_names_are_rejected_instead_of_last_wins(self):
        declaration, name, record = self.private_fixture()
        self.write_domain({"items": [declaration]})
        other = dict(record, elaboratedType="Conflicting duplicate")
        (self.exports / "private.jsonl").write_text(
            json.dumps(record) + "\n" + json.dumps(other) + "\n", encoding="utf-8"
        )
        self.write_curation({
            "id": "fixture-foo",
            "fullName": "Fixture.foo",
            "sourceHash": "abc123",
            "fullSourceSha256": self.full_hash,
            "kernelName": name,
        })
        worker.main()
        item = self.queue()["items"][0]
        self.assertFalse(item["fields"]["deps_checked"])
        self.assertEqual(item["kernelMatchBasis"], "private-override-rejected")
        self.assertNotIn("kernelName", item)
        self.assertEqual(item["rejectedKernelName"], name)

    def test_legacy_public_exact_name_match_is_unchanged_without_override(self):
        declaration, _name, record = self.private_fixture()
        record.update({"name": "Fixture.foo", "isPrivate": False, "isInternal": False})
        self.write_domain({"items": [declaration]})
        self.write_kernel(record)
        worker.main()
        item = self.queue()["items"][0]
        self.assertTrue(item["fields"]["deps_checked"])
        self.assertNotIn("kernelMatchBasis", item)

    def test_private_override_takes_precedence_over_public_namesake_record(self):
        declaration, name, private_record = self.private_fixture()
        public_record = dict(private_record, name="Fixture.foo", isPrivate=False,
                             isInternal=False, elaboratedType="Wrong namesake")
        self.write_domain({"items": [declaration]})
        (self.exports / "private.jsonl").write_text(
            json.dumps(public_record) + "\n" + json.dumps(private_record) + "\n", encoding="utf-8"
        )
        self.write_curation({
            "id": "fixture-foo",
            "fullName": "Fixture.foo",
            "sourceHash": "abc123",
            "fullSourceSha256": self.full_hash,
            "kernelName": name,
        })
        worker.main()
        item = self.queue()["items"][0]
        self.assertTrue(item["fields"]["deps_checked"])
        self.assertEqual(item["kernelName"], name)
        self.assertEqual(item["kernelMatchBasis"], "curation-private-name-v1")
        player = json.loads((self.players / "rh.json").read_text(encoding="utf-8"))["players"]["fixture-foo"]
        self.assertEqual(player["elaboratedType"], "Real → Complex")

    def test_internal_record_is_not_matched_globally_even_with_exact_name(self):
        declaration, name, record = self.private_fixture()
        declaration["fullName"] = name
        self.write_domain({"items": [declaration]})
        self.write_kernel(record)
        worker.main()
        item = self.queue()["items"][0]
        self.assertFalse(item["fields"]["deps_checked"])
        summary = json.loads((self.atlas / "work-queue.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["kernelExportStats"]["matchedAtlasDeclarations"], 0)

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
