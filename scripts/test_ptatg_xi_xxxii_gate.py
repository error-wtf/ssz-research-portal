#!/usr/bin/env python3
"""Unit & mutation tests for check_ptatg_xi_xxxii_gate.py."""
from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts import check_ptatg_xi_xxxii_gate as gate

ROOT = Path(__file__).resolve().parent.parent


class TestPTATGXiXxxiiGate(unittest.TestCase):
    def test_gate_passes_on_real_tree(self) -> None:
        info = gate.verify_ptatg_xi_xxxii(ROOT)
        self.assertGreaterEqual(info["checked_files"], 7)
        self.assertLess(info["volterra_err"], 1e-11)

    def test_mutation_rejects_fake_closed_rh(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "data" / "ptatg-xi-xxxii", tmp / "data" / "ptatg-xi-xxxii")
            shutil.copy2(ROOT / "ptatg-xi-xxxii.html", tmp / "ptatg-xi-xxxii.html")
            p = tmp / "data" / "ptatg-xi-xxxii" / "PTATG_XI_XXXII_RESULTS.json"
            obj = json.loads(p.read_text(encoding="utf-8"))
            obj["status_ledger"]["standalone_casu_casu_ptatg_rh"] = "CLOSED"
            p.write_text(json.dumps(obj), encoding="utf-8")
            with self.assertRaises(ValueError):
                gate.verify_ptatg_xi_xxxii(tmp)

    def test_mutation_rejects_nanoda_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "data" / "ptatg-xi-xxxii", tmp / "data" / "ptatg-xi-xxxii")
            shutil.copy2(ROOT / "ptatg-xi-xxxii.html", tmp / "ptatg-xi-xxxii.html")
            p = tmp / "data" / "ptatg-xi-xxxii" / "PTATG_XI_XXXII_NANODA_REPORT.json"
            obj = json.loads(p.read_text(encoding="utf-8"))
            obj["nanoda_stdout_identical"] = False
            p.write_text(json.dumps(obj), encoding="utf-8")
            with self.assertRaises(ValueError):
                gate.verify_ptatg_xi_xxxii(tmp)


if __name__ == "__main__":
    unittest.main()
