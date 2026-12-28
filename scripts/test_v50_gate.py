"""Mutation tests for scripts/check_v50_gate.py."""
from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts.check_v50_gate import verify_v50

ROOT = Path(__file__).resolve().parent.parent


class TestV50Gate(unittest.TestCase):
    def _clone(self, tmp: str) -> Path:
        dest = Path(tmp)
        shutil.copytree(ROOT / "data" / "v50", dest / "data" / "v50")
        shutil.copy2(ROOT / "v50.html", dest / "v50.html")
        return dest

    def test_current_passes(self) -> None:
        self.assertEqual(verify_v50(ROOT)["theorems_v37_v50"], 46)

    def test_rejects_pdf(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            d = self._clone(tmp)
            (d / "data" / "v50" / "leak.pdf").write_bytes(b"%PDF")
            with self.assertRaisesRegex(ValueError, "forbidden PDFs"):
                verify_v50(d)

    def test_rejects_tamper(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            d = self._clone(tmp)
            p = d / "data" / "v50" / "V42_V50_RESULTS.json"
            p.write_text(p.read_text(encoding="utf-8") + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                verify_v50(d)

    def test_rejects_rh_overclaim(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            d = self._clone(tmp)
            h = d / "v50.html"
            h.write_text(h.read_text(encoding="utf-8").replace("remains OPEN", "is SOLVED"), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "standalone RH"):
                verify_v50(d)


if __name__ == "__main__":
    unittest.main()
