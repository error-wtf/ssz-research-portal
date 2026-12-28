#!/usr/bin/env python3
"""Unit & mutation tests for check_ptatg_xxxiii_gate.py."""
from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts import check_ptatg_xxxiii_gate as gate

ROOT = Path(__file__).resolve().parent.parent


class TestPTATGXxxiiiGate(unittest.TestCase):
    def test_real_tree_passes(self) -> None:
        info = gate.verify_ptatg_xxxiii(ROOT)
        self.assertEqual(info["theorems"], 8)
        self.assertLess(info["delay_err"], 1e-11)

    def test_mutation_rejects_closed_stability_claim(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "data" / "ptatg-xxxiii", tmp / "data" / "ptatg-xxxiii")
            shutil.copy2(ROOT / "ptatg-xxxiii.html", tmp / "ptatg-xxxiii.html")
            p = tmp / "data" / "ptatg-xxxiii" / "PTATG_XXXIII_DELAY_RESULTS.json"
            obj = json.loads(p.read_text(encoding="utf-8"))
            obj["status_ledger"]["unconditional_delay_stability_producer"] = "CLOSED"
            p.write_text(json.dumps(obj), encoding="utf-8")
            with self.assertRaises(ValueError):
                gate.verify_ptatg_xxxiii(tmp)


if __name__ == "__main__":
    unittest.main()
