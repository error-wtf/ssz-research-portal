#!/usr/bin/env python3
"""Local regression checks for the versioned A4 clean-room evidence."""
import hashlib
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import reproduce_a4_projekte_excerpt as reproduction  # noqa: E402

EVIDENCE = ROOT / "data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class ReproductionArtifactTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = json.loads((EVIDENCE / "reproduction-inputs.json").read_text(encoding="utf-8"))
        cls.report = json.loads((EVIDENCE / "reproduction/reproduction.json").read_text(encoding="utf-8"))

    def test_fixed_input_hashes_match_versioned_artifacts(self):
        for key in ("excerpt", "probe", "kernelPin", "exporter"):
            entry = self.inputs[key]
            self.assertEqual(sha(ROOT / entry["path"]), entry["sha256"], key)

    def test_fresh_report_records_positive_exits_and_expected_hashes(self):
        self.assertTrue(self.report["ok"])
        self.assertTrue(self.report["recordEqualsPin"])
        self.assertTrue(self.report["noSorryAx"])
        self.assertEqual(
            self.report["exitCodes"],
            {"compile": 0, "kernelExport": 0, "axiomProbe": 0},
        )
        for key in ("oleanSha256", "compileLogSha256", "exportLogSha256", "probeLogSha256"):
            self.assertEqual(self.report[key], self.inputs["expected"][key], key)
        self.assertEqual(self.report["axioms"], ["Classical.choice", "Quot.sound", "propext"])

    def test_published_logs_match_report_and_export_record_matches_pin(self):
        artifacts = self.report["artifacts"]
        for key, filename in artifacts.items():
            path = EVIDENCE / "reproduction" / filename
            report_key = {
                "compileLog": "compileLogSha256",
                "kernelExportLog": "exportLogSha256",
                "axiomProbeLog": "probeLogSha256",
            }[key]
            self.assertEqual(sha(path), self.report[report_key], key)
        records = [
            json.loads(line)
            for line in (EVIDENCE / "reproduction/export.log").read_text(encoding="utf-8").splitlines()
            if line.startswith("{")
        ]
        target = [record for record in records if record.get("name") == "TotDeriv.a4"]
        pin_lines = (ROOT / self.inputs["kernelPin"]["path"]).read_text(encoding="utf-8").splitlines()
        pin = [json.loads(line) for line in pin_lines if line.startswith("{")]
        self.assertEqual(len(records), 21)
        self.assertEqual(target, pin)
        self.assertNotIn("value", target[0])
        self.assertNotIn("valueTerm", target[0])

    def test_public_text_guard_rejects_private_paths_and_bad_characters(self):
        private = "/" + "home" + "/" + "example"
        with self.assertRaises(RuntimeError):
            reproduction.public_text(private.encode(), "test")
        with self.assertRaises(RuntimeError):
            reproduction.public_text(("bad" + chr(0xAD)).encode(), "test")

    def test_public_page_has_precise_scope_and_reproduction_links(self):
        page = (ROOT / "proofs/totderiv-a4.html").read_text(encoding="utf-8")
        self.assertEqual(page.count('<p class="muted">Individuelle Definitionsseite'), 1)
        self.assertIn("A4-RECORDABGLEICH NACHGEWIESEN", page)
        self.assertIn("Der Kernel-Record enthält <strong>kein Wertterm-Feld</strong>", page)
        self.assertIn("reproduction/reproduction.json", page)
        self.assertIn(sha(EVIDENCE / "reproduction/reproduction.json"), page)
        self.assertIn(self.inputs["excerpt"]["sha256"], page)
        for forbidden in (
            "RECORD-VERSIONUNABHÄNGIGKEIT BEWIESEN",
            "Record versionsunabhaengig bewiesen",
            "über alle drei Fassungen <strong>empirisch bewiesen</strong>",
            "Elaborierter Wertterm</strong> (Kernel-Record)",
        ):
            self.assertNotIn(forbidden, page)
        for href in (
            "../docs/SCIENTIFIC_INTEGRITY.md",
            "../scripts/reproduce_a4_projekte_excerpt.py",
            "../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/minimal-excerpt-E067B2A3Derivative.lean",
        ):
            self.assertIn(href, page)
            self.assertTrue((ROOT / "proofs" / href).resolve().is_file(), href)


if __name__ == "__main__":
    unittest.main()
