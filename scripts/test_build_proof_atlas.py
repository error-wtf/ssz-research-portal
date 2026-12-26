#!/usr/bin/env python3
"""Regression tests for build_proof_atlas derived audit counts."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from build_proof_atlas import (
    candidate_declaration_rows,
    candidate_namespaces,
    count_sorry_tokens,
    parse_compile_log_evidence,
    stable_id,
    tracked_lean_paths,
)


class CountSorryTokensTest(unittest.TestCase):
    def test_actual_sorry_placeholder_counted(self):
        self.assertEqual(count_sorry_tokens("theorem foo : True := by\n  sorry\n"), 1)
        self.assertEqual(count_sorry_tokens("def x := sorry"), 1)

    def test_doc_comments_mentioning_sorry_not_counted(self):
        src = (
            "/-\nAlle Sätze sind ohne `sorry` bewiesen.\n-/\n"
            "-- ohne sorry, nur Standardaxiome\n"
            "theorem foo : True := by\n  trivial\n"
        )
        self.assertEqual(count_sorry_tokens(src), 0)

    def test_nested_block_comments(self):
        src = "/- outer /- inner sorry -/ still comment sorry -/\ntheorem foo : True := by\n  trivial\n"
        self.assertEqual(count_sorry_tokens(src), 0)

    def test_string_literals_not_counted(self):
        self.assertEqual(count_sorry_tokens('def s : String := "sorry"'), 0)

    def test_mixed(self):
        src = "-- comment sorry\ntheorem a : True := by\n  sorry\n/- block sorry -/\ntheorem b : True := by\n  trivial\n"
        self.assertEqual(count_sorry_tokens(src), 1)


class CandidateExtractionTest(unittest.TestCase):
    def test_existing_endpoint_id_is_unchanged(self):
        self.assertEqual(
            stable_id("eigen/riemann/lean-bridge/EndpointBounds.lean", "endpoint_C_positive", 18),
            "endpoint_c_positive-1552b4abf4",
        )

    def test_multiline_attribute_private_unicode_and_nested_namespace(self):
        src = (
            "namespace Outer\n"
            "section\n"
            "namespace Inner.Deep\n"
            "@[simp]\n"
            "private theorem γ? : True := by trivial\n"
            "end Inner.Deep\n"
            "end\n"
            "end Outer\n"
        )
        rows, exclusions, status = candidate_declaration_rows("Test.lean", src)
        self.assertEqual(exclusions, [])
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["line"], 5)
        self.assertTrue(rows[0]["private"])
        namespaces, warnings = candidate_namespaces(src, rows)
        self.assertEqual(namespaces, ["Outer.Inner.Deep"])
        self.assertEqual(warnings, [])
        self.assertFalse(status["unclosedBlockComment"])

    def test_unicode_name_preserves_legacy_id_as_alias(self):
        src = "def mason₁ (x : ℝ) : ℝ := x\n"
        rows, exclusions, _status = candidate_declaration_rows("Mason.lean", src)
        self.assertEqual(exclusions, [])
        self.assertEqual(rows[0]["name"], "mason₁")
        self.assertEqual(rows[0]["_idName"], "mason")
        self.assertEqual(rows[0]["_idBasis"], "legacy-unicode-alias")
        self.assertEqual(stable_id("Mason.lean", rows[0]["_idName"], 1), stable_id("Mason.lean", "mason", 1))

    def test_unclosed_comment_is_exclusion_not_a_theorem(self):
        src = "/- unclosed\n- /\ntheorem hidden : True := by trivial\n"
        rows, exclusions, status = candidate_declaration_rows("Historical.lean", src)
        self.assertEqual(rows, [])
        self.assertTrue(status["unclosedBlockComment"])
        self.assertEqual(len(exclusions), 1)
        self.assertEqual(exclusions[0]["reason"], "legacy-regex-inside-comment-or-string")
        self.assertEqual(exclusions[0]["name"], "hidden")

    def test_compile_log_exposes_source_hash_and_full_axiom_name(self):
        digest = "a" * 64
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "Example.compile.log"
            path.write_text(f"QUELLE {digest}\n'Outer.Example.proved' depends on axioms: [propext]\nENDE 0\n")
            evidence = parse_compile_log_evidence(path)
        self.assertTrue(evidence["ok"])
        self.assertEqual(evidence["sourceSha256"], digest)
        self.assertEqual(evidence["fullAxioms"]["Outer.Example.proved"], ["propext"])
        self.assertEqual(evidence["axioms"]["proved"], ["propext"])

    def test_tracked_tree_has_no_root_allowlist(self):
        repo = Path(__file__).resolve().parent.parent.parent / "beweise-repo"
        paths = tracked_lean_paths(repo)
        relatives = {path.relative_to(repo).as_posix() for path in paths}
        self.assertEqual(len(paths), 2480)
        self.assertTrue(any(path.startswith("quellen/") for path in relatives))
        self.assertTrue(any(path.startswith("third-party/") for path in relatives))


if __name__ == "__main__":
    unittest.main()
