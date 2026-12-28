#!/usr/bin/env python3
"""Unit & mutation tests for check_ptatg_xxxiv_xxxviii_gate.py."""
from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts import check_ptatg_xxxiv_xxxviii_gate as gate

ROOT = Path(__file__).resolve().parent.parent


class TestPTATGXxxivXxxviiiGate(unittest.TestCase):
    def test_real_tree_passes(self) -> None:
        info = gate.verify_ptatg_xxxiv_xxxviii(ROOT)
        self.assertEqual(info["modules"], 4)
        self.assertEqual(info["theorems"], 19)
        self.assertAlmostEqual(info["r"], 0.7286472389981836, places=12)

    def test_mutation_rejects_closed_boundary_producer(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "data" / "ptatg-xxxiv-xxxviii", tmp / "data" / "ptatg-xxxiv-xxxviii")
            shutil.copy2(ROOT / "ptatg-xxxiv-xxxviii.html", tmp / "ptatg-xxxiv-xxxviii.html")
            p = tmp / "data" / "ptatg-xxxiv-xxxviii" / "PTATG_XXXIV_XXXVIII_RESULTS.json"
            obj = json.loads(p.read_text(encoding="utf-8"))
            obj["status_ledger"]["unconditional_boundary_producer"] = "CLOSED"
            p.write_text(json.dumps(obj), encoding="utf-8")
            with self.assertRaises(ValueError):
                gate.verify_ptatg_xxxiv_xxxviii(tmp)

    def test_mutation_rejects_missing_open_banner(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "data" / "ptatg-xxxiv-xxxviii", tmp / "data" / "ptatg-xxxiv-xxxviii")
            hp = tmp / "ptatg-xxxiv-xxxviii.html"
            hp.write_text((ROOT / "ptatg-xxxiv-xxxviii.html").read_text(encoding="utf-8").replace("STRICTLY OPEN", "PROVED"), encoding="utf-8")
            with self.assertRaises(ValueError):
                gate.verify_ptatg_xxxiv_xxxviii(tmp)


if __name__ == "__main__":
    unittest.main()
