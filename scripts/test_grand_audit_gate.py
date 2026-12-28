"""Mutation tests ensuring scripts/check_grand_audit_gate.py rejects every violation."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from check_grand_audit_gate import verify_root  # noqa: E402


def refresh_sums(ga_dir: Path) -> None:
    lines = []
    for p in sorted(ga_dir.iterdir()):
        if p.is_file() and p.name != "AUDIT_SHA256SUMS":
            lines.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}")
    (ga_dir / "AUDIT_SHA256SUMS").write_text("\n".join(lines) + "\n", encoding="utf-8")


class GrandAuditGateMutationTests(unittest.TestCase):
    def _clone_minimal(self, td: str) -> Path:
        dest = Path(td)
        shutil.copytree(ROOT / "data" / "grand-audit", dest / "data" / "grand-audit")
        (dest / "data" / "provenance.json").write_bytes((ROOT / "data" / "provenance.json").read_bytes())
        (dest / "observations.html").write_bytes((ROOT / "observations.html").read_bytes())
        return dest

    def test_clean_tree_passes(self) -> None:
        res = verify_root(ROOT)
        self.assertGreaterEqual(res["checksums_verified"], 20)
        self.assertGreaterEqual(res["anti_circ_checks"], 10)

    def test_rejects_pdf_in_audit_bundle(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            r = self._clone_minimal(td)
            (r / "data" / "grand-audit" / "leak.pdf").write_bytes(b"%PDF-1.4")
            refresh_sums(r / "data" / "grand-audit")
            with self.assertRaisesRegex(ValueError, "PDF"):
                verify_root(r)

    def test_rejects_checksum_tamper(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            r = self._clone_minimal(td)
            p = r / "data" / "grand-audit" / "SSZ_GR_BLIND_COMPARISON.csv"
            p.write_text(p.read_text(encoding="utf-8") + "\ntampered\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                verify_root(r)

    def test_rejects_missing_doi_and_archive(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            r = self._clone_minimal(td)
            p = r / "data" / "grand-audit" / "ORIGINAL_OBSERVATION_MANIFEST.json"
            d = json.loads(p.read_text(encoding="utf-8"))
            d["empirical_cases"][0]["doi"] = None
            d["empirical_cases"][0]["archive_url"] = None
            p.write_text(json.dumps(d), encoding="utf-8")
            refresh_sums(r / "data" / "grand-audit")
            with self.assertRaisesRegex(ValueError, "missing DOI"):
                verify_root(r)

    def test_rejects_cosmological_quasar_in_empirical(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            r = self._clone_minimal(td)
            p = r / "data" / "grand-audit" / "ORIGINAL_OBSERVATION_MANIFEST.json"
            d = json.loads(p.read_text(encoding="utf-8"))
            d["empirical_cases"].append({
                "obs_id": "FAKE_QUASAR", "object": "3C 279", "doi": "10.1/fake",
                "units": "dimensionless", "input_independence_note": "x", "observable_type": "z", "inputs": {},
            })
            p.write_text(json.dumps(d), encoding="utf-8")
            refresh_sums(r / "data" / "grand-audit")
            with self.assertRaisesRegex(ValueError, "cosmological quasar"):
                verify_root(r)

    def test_rejects_failed_anti_circularity_check(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            r = self._clone_minimal(td)
            p = r / "data" / "grand-audit" / "ANTI_CIRCULARITY_CERTIFICATE.json"
            d = json.loads(p.read_text(encoding="utf-8"))
            d["checks"]["target_permutation_test"]["passed"] = False
            p.write_text(json.dumps(d), encoding="utf-8")
            refresh_sums(r / "data" / "grand-audit")
            with self.assertRaisesRegex(ValueError, "anti-circularity check failed"):
                verify_root(r)

    def test_rejects_summary_drift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            r = self._clone_minimal(td)
            p = r / "data" / "grand-audit" / "grand-audit-summary.json"
            d = json.loads(p.read_text(encoding="utf-8"))
            d["generations"]["gen3_anti_circular_blind"]["m1_headline_chi2"] = 0.01
            p.write_text(json.dumps(d), encoding="utf-8")
            refresh_sums(r / "data" / "grand-audit")
            with self.assertRaisesRegex(ValueError, "m1_headline_chi2 mismatch"):
                verify_root(r)

    def test_rejects_unflagged_110_111_tested_badge(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            r = self._clone_minimal(td)
            obs = r / "observations.html"
            obs.write_text(obs.read_text(encoding="utf-8").replace(
                'class="badge caveat">HISTORICAL · CONTAMINATED (retired 2026-12-28)<',
                'class="badge tested">110/111 combined outcomes<',
            ), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "contaminated claim promoted"):
                verify_root(r)

    def test_rejects_misclassified_historical_beta(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            r = self._clone_minimal(td)
            p = r / "data" / "provenance.json"
            d = json.loads(p.read_text(encoding="utf-8"))
            for ch in d["chains"]:
                if "5/2" in ch["formula"]:
                    ch["status"] = "EMPIRICALLY_VALIDATED"
            p.write_text(json.dumps(d), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "FALSIFIED_WITHIN_SCOPE"):
                verify_root(r)


if __name__ == "__main__":
    unittest.main()
