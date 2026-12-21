#!/usr/bin/env python3
"""Regression tests for build_atlas_queue payload-shape handling."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from build_atlas_queue import domain_declarations, module_hash_tables


class DomainDeclarationsTest(unittest.TestCase):
    def test_dict_shaped_payload(self):
        payload = {"domain": "rh", "count": 2, "items": [{"id": "a"}, {"id": "b"}]}
        self.assertEqual(domain_declarations(payload), [{"id": "a"}, {"id": "b"}])

    def test_list_shaped_payload(self):
        # Regression: payload.get was called before the list check, raising
        # AttributeError on bare-list domain files.
        payload = [{"id": "a"}, {"id": "b"}]
        self.assertEqual(domain_declarations(payload), [{"id": "a"}, {"id": "b"}])

    def test_list_payload_filters_non_dict_entries(self):
        payload = [{"id": "a"}, "junk", 42, None]
        self.assertEqual(domain_declarations(payload), [{"id": "a"}])

    def test_dict_without_items(self):
        self.assertEqual(domain_declarations({"domain": "rh"}), [])
        self.assertEqual(domain_declarations({"items": "not-a-list"}), [])

    def test_invalid_payload_shapes(self):
        for bad in (None, "string", 42, 3.14):
            self.assertEqual(domain_declarations(bad), [])


class ModuleHashTablesTest(unittest.TestCase):
    def test_dict_shaped_modules_payload(self):
        payload = {"modules": [
            {"file": "a.lean", "sha256": "prefix1", "fullSourceSha256": "f" * 64},
            {"file": "b.lean", "sha256": "prefix2"},
        ]}
        prefixes, fulls = module_hash_tables(payload)
        self.assertEqual(prefixes, {"a.lean": "prefix1", "b.lean": "prefix2"})
        self.assertEqual(fulls, {"a.lean": "f" * 64, "b.lean": ""})

    def test_list_shaped_modules_payload(self):
        payload = [{"file": "a.lean", "sha256": "prefix1", "fullSourceSha256": "f" * 64}]
        prefixes, fulls = module_hash_tables(payload)
        self.assertEqual(prefixes, {"a.lean": "prefix1"})
        self.assertEqual(fulls, {"a.lean": "f" * 64})

    def test_invalid_payloads(self):
        self.assertEqual(module_hash_tables(None), ({}, {}))
        self.assertEqual(module_hash_tables({"modules": "junk"}), ({}, {}))
        self.assertEqual(module_hash_tables(["junk", {"sha256": "x"}]), ({}, {}))


if __name__ == "__main__":
    unittest.main()
