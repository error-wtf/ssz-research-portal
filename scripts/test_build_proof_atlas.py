#!/usr/bin/env python3
"""Regression tests for build_proof_atlas derived audit counts."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from build_proof_atlas import count_sorry_tokens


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


if __name__ == "__main__":
    unittest.main()
