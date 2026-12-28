#!/usr/bin/env python3
"""Mutation tests for scripts/check_v56_v60_master_gate.py and V56-V60 sub-gates."""
from __future__ import annotations

import hashlib
import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts.check_v56_v60_master_gate import ROOT, verify_v56_v60_master


class TestV56V60Gates(unittest.TestCase):
    def _clone(self, tmp: str) -> Path:
        dst = Path(tmp) / "portal"
        (dst / "data").mkdir(parents=True)
        shutil.copytree(ROOT / "data" / "v56-v60", dst / "data" / "v56-v60")
        for pg in ("v56.html", "v57.html", "v58.html", "v59.html", "v60.html", "v56-v60.html"):
            shutil.copy2(ROOT / pg, dst / pg)
        return dst

    def _rehash(self, dst: Path, rel: str) -> None:
        vdir = dst / "data" / "v56-v60"
        sums = vdir / "V56_V60_SHA256SUMS"
        out = []
        for line in sums.read_text(encoding="utf-8").splitlines():
            h, r = line.split(None, 1)
            if r == rel:
                h = hashlib.sha256((vdir / rel).read_bytes()).hexdigest()
            out.append(f"{h}  {r}")
        sums.write_text("\n".join(out) + "\n", encoding="utf-8")

    def test_live_tree_passes(self) -> None:
        st = verify_v56_v60_master(ROOT)
        self.assertEqual(st["modules"], 36)
        self.assertGreaterEqual(st["theorems"], 90)

    def test_forbidden_pdf_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dst = self._clone(tmp)
            (dst / "data" / "v56-v60" / "leak.pdf").write_bytes(b"%PDF-1.4")
            with self.assertRaisesRegex(ValueError, "forbidden PDFs"):
                verify_v56_v60_master(dst)

    def test_tampered_checksum_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dst = self._clone(tmp)
            p = dst / "data" / "v56-v60" / "MASTER_RESEARCH_REPORT.md"
            p.write_text(p.read_text(encoding="utf-8") + "\nTAMPER", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                verify_v56_v60_master(dst)

    def test_axiom_drift_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dst = self._clone(tmp)
            p = dst / "data" / "v56-v60" / "V56_V60_NANODA_REPORT.json"
            d = json.loads(p.read_text(encoding="utf-8"))
            d["permitted_axioms"].append("sorryAx")
            p.write_text(json.dumps(d), encoding="utf-8")
            self._rehash(dst, "V56_V60_NANODA_REPORT.json")
            with self.assertRaisesRegex(ValueError, "axiom allowlist"):
                verify_v56_v60_master(dst)

    def test_rh_promotion_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dst = self._clone(tmp)
            p = dst / "v60.html"
            p.write_text(p.read_text(encoding="utf-8").replace("Standalone Casu–Casu PTATG RH: OPEN", "RH SOLVED"), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "OPEN"):
                verify_v56_v60_master(dst)

    def test_zenodo_erratum_removal_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dst = self._clone(tmp)
            p = dst / "v59.html"
            p.write_text(p.read_text(encoding="utf-8").replace("6515984", "REDACTED"), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "6515984"):
                verify_v56_v60_master(dst)

    def test_v56_open_status_tamper_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            dst = self._clone(tmp)
            p = dst / "data" / "v56-v60" / "V56_COVARIANT_ACTION_RESULTS.json"
            d = json.loads(p.read_text(encoding="utf-8"))
            d["honest_status"]["unified_covariant_background_independent_action_for_M1_V43_V44_V46_V47"] = "CLOSED"
            p.write_text(json.dumps(d), encoding="utf-8")
            self._rehash(dst, "V56_COVARIANT_ACTION_RESULTS.json")
            with self.assertRaisesRegex(ValueError, "OPEN"):
                verify_v56_v60_master(dst)


if __name__ == "__main__":
    unittest.main()
