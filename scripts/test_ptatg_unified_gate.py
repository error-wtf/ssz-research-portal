#!/usr/bin/env python3
"""Unit & mutation tests for check_ptatg_unified_gate.py."""
from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts import check_ptatg_unified_gate as gate

ROOT = Path(__file__).resolve().parent.parent


class TestPTATGUnifiedGate(unittest.TestCase):
    def test_real_tree_passes(self) -> None:
        info = gate.verify_ptatg_unified(ROOT)
        self.assertEqual(info["modules"], 15)
        self.assertEqual(info["theorems"], 112)

    def test_mutation_rejects_closed_core_pair_producer(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "data" / "ptatg-unified", tmp / "data" / "ptatg-unified")
            shutil.copy2(ROOT / "ptatg-unified-closure.html", tmp / "ptatg-unified-closure.html")
            p = tmp / "data" / "ptatg-unified" / "PTATG_UNIFIED_RESULTS.json"
            obj = json.loads(p.read_text(encoding="utf-8"))
            obj["status_ledger"]["unconditional_a11_core_pair_producer"] = "CLOSED"
            p.write_text(json.dumps(obj), encoding="utf-8")
            with self.assertRaises(ValueError):
                gate.verify_ptatg_unified(tmp)

    def test_mutation_rejects_hybrid_conflation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "data" / "ptatg-unified", tmp / "data" / "ptatg-unified")
            shutil.copy2(ROOT / "ptatg-unified-closure.html", tmp / "ptatg-unified-closure.html")
            p = tmp / "data" / "ptatg-unified" / "PTATG_UNIFIED_RESULTS.json"
            obj = json.loads(p.read_text(encoding="utf-8"))
            obj["status_ledger"]["hybrid_rh_55e7c15"] = "STANDALONE"
            p.write_text(json.dumps(obj), encoding="utf-8")
            with self.assertRaises(ValueError):
                gate.verify_ptatg_unified(tmp)


    def test_mutation_rejects_liouville_monotonicity_violation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "data" / "ptatg-unified", tmp / "data" / "ptatg-unified")
            shutil.copy2(ROOT / "ptatg-unified-closure.html", tmp / "ptatg-unified-closure.html")
            p = tmp / "data" / "ptatg-unified" / "PTATG_LIOUVILLE_PARITY_TENSOR_RESULTS.json"
            obj = json.loads(p.read_text(encoding="utf-8"))
            obj["monotonicity_tower"]["rows"][-1]["P_D"]["L"] = obj["monotonicity_tower"]["rows"][-1]["L0"] + 0.5
            p.write_text(json.dumps(obj), encoding="utf-8")
            with self.assertRaises(ValueError):
                gate.verify_ptatg_unified(tmp)

if __name__ == "__main__":
    unittest.main()
