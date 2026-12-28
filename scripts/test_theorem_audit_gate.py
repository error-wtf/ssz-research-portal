#!/usr/bin/env python3
"""Unit & mutation tests for check_theorem_audit_gate.py."""
from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts import check_theorem_audit_gate as gate

ROOT = Path(__file__).resolve().parent.parent


class TestTheoremAuditGate(unittest.TestCase):
    def test_real_tree_passes(self) -> None:
        info = gate.verify_theorem_audit(ROOT)
        self.assertEqual(info["theorems"], 194)
        self.assertEqual(info["modules"], 56)

    def test_mutation_rejects_inflated_class_D_to_A(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "data" / "theorem-audit", tmp / "data" / "theorem-audit")
            for p in ("tests.html", "metric.html", "ssz-v34.html", "theory.html"):
                shutil.copy2(ROOT / p, tmp / p)
            jp = tmp / "data" / "theorem-audit" / "SEMANTIC_THEOREM_AUDIT_186.json"
            d = json.loads(jp.read_text(encoding="utf-8"))
            for r in d["theorems"]:
                if r["theorem"] == "SSZ.V59.Identifiability.nicer_elongated_indistinguishable":
                    r["class"] = "A"
            jp.write_text(json.dumps(d), encoding="utf-8")
            with self.assertRaises(ValueError):
                gate.verify_theorem_audit(tmp)

    def test_mutation_rejects_missing_tests_contaminated_banner(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "data" / "theorem-audit", tmp / "data" / "theorem-audit")
            for p in ("tests.html", "metric.html", "ssz-v34.html", "theory.html"):
                shutil.copy2(ROOT / p, tmp / p)
            tp = tmp / "tests.html"
            tp.write_text(tp.read_text(encoding="utf-8").replace("CONTAMINATED — RETIRED AS EMPIRICAL VALIDATION", "HISTORICAL"), encoding="utf-8")
            with self.assertRaises(ValueError):
                gate.verify_theorem_audit(tmp)


if __name__ == "__main__":
    unittest.main()
