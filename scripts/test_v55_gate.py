#!/usr/bin/env python3
"""Mutation tests for scripts/check_v55_gate.py."""
from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts.check_v55_gate import ROOT, verify_v55


class TestV55Gate(unittest.TestCase):
    def _clone(self, tmp: str) -> Path:
        dst = Path(tmp) / "portal"
        (dst / "data").mkdir(parents=True)
        shutil.copytree(ROOT / "data" / "v55", dst / "data" / "v55")
        shutil.copy2(ROOT / "v55.html", dst / "v55.html")
        return dst

    def test_live_tree_passes(self) -> None:
        res = verify_v55(ROOT)
        self.assertEqual(res["theorems_v51_v55"], 8)

    def test_tampered_checksum_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dst = self._clone(tmp)
            p = dst / "data" / "v55" / "V51_V55_POST_V50_REPORT.md"
            p.write_text(p.read_text(encoding="utf-8") + "\nTAMPER", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                verify_v55(dst)

    def test_forbidden_pdf_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dst = self._clone(tmp)
            (dst / "data" / "v55" / "leak.pdf").write_bytes(b"%PDF-1.4")
            with self.assertRaisesRegex(ValueError, "forbidden PDFs"):
                verify_v55(dst)

    def test_rh_promotion_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dst = self._clone(tmp)
            p = dst / "v55.html"
            p.write_text(p.read_text(encoding="utf-8").replace("Standalone Casu–Casu PTATG RH remains OPEN", "RH solved"), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "OPEN"):
                verify_v55(dst)

    def test_axiom_drift_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dst = self._clone(tmp)
            p = dst / "data" / "v55" / "V51_V55_NANODA_REPORT.json"
            d = json.loads(p.read_text(encoding="utf-8"))
            d["permitted_axioms"].append("sorryAx")
            p.write_text(json.dumps(d), encoding="utf-8")
            # Re-hash so we test the axiom check itself rather than SHA-256 check
            import hashlib
            sums = dst / "data" / "v55" / "V55_SHA256SUMS"
            lines = []
            for line in sums.read_text(encoding="utf-8").splitlines():
                h, rel = line.split(None, 1)
                if rel == "V51_V55_NANODA_REPORT.json":
                    h = hashlib.sha256(p.read_bytes()).hexdigest()
                lines.append(f"{h}  {rel}")
            sums.write_text("\n".join(lines) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "axiom allowlist"):
                verify_v55(dst)


if __name__ == "__main__":
    unittest.main()
