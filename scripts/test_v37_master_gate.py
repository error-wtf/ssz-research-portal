"""Mutation tests for scripts/check_v37_master_gate.py."""
from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts.check_v37_master_gate import verify_v37_master

ROOT = Path(__file__).resolve().parent.parent


class TestV37MasterGate(unittest.TestCase):
    def _clone_minimal(self, tmp: str) -> Path:
        dest = Path(tmp)
        shutil.copytree(ROOT / "data" / "v37-master", dest / "data" / "v37-master")
        shutil.copy2(ROOT / "v37-master.html", dest / "v37-master.html")
        return dest

    def test_current_tree_passes(self) -> None:
        stats = verify_v37_master(ROOT)
        self.assertGreaterEqual(stats["nanoda_suites"], 5)
        self.assertEqual(stats["patches"], 9)

    def test_pdf_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dest = self._clone_minimal(tmp)
            (dest / "data" / "v37-master" / "forbidden.pdf").write_bytes(b"%PDF-1.4")
            with self.assertRaisesRegex(ValueError, "forbidden PDFs"):
                verify_v37_master(dest)

    def test_checksum_tamper_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dest = self._clone_minimal(tmp)
            f = dest / "data" / "v37-master" / "V37_V47_VERIFICATION.json"
            f.write_text(f.read_text(encoding="utf-8") + " ", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                verify_v37_master(dest)

    def test_extra_axiom_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dest = self._clone_minimal(tmp)
            p = dest / "data" / "v37-master" / "NANODA_LIVE_REPLAY_REPORT.json"
            obj = json.loads(p.read_text(encoding="utf-8"))
            obj["permitted_axioms"].append("sorryAx")
            p.write_text(json.dumps(obj), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch|axiom"):
                verify_v37_master(dest)

    def test_rh_overclaim_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dest = self._clone_minimal(tmp)
            page = dest / "v37-master.html"
            page.write_text(page.read_text(encoding="utf-8").replace("remains OPEN", "is CLOSED"), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "standalone RH"):
                verify_v37_master(dest)


if __name__ == "__main__":
    unittest.main()
