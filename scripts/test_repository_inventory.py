#!/usr/bin/env python3
from __future__ import annotations

import hashlib
import json
import runpy
import unittest
from collections import Counter
from pathlib import Path

PORTAL = Path(__file__).resolve().parent.parent
REPO = PORTAL.parent / "beweise-repo"
INVENTORY = runpy.run_path(str(PORTAL / "scripts/repository_inventory.py"))
ENVIRONMENT = runpy.run_path(str(PORTAL / "scripts/lean_environment_inventory.py"))


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class LexicalInventoryTests(unittest.TestCase):
    def test_mask_and_additive_declaration_forms(self):
        source = '''/- theorem commentedOut : False := by sorry -/
-- lemma alsoCommented : False := by sorry
def text := "theorem inString : False"
@[simp] theorem realTheorem : True := by trivial
example : 1 = 1 := by rfl
private noncomputable def helpers (x : ℝ) : ℝ := x
theorem γ? : True := by trivial
'''
        declarations = INVENTORY["lexical_declarations"](source)
        self.assertEqual(
            Counter(item["kind"] for item in declarations),
            Counter({"theorem": 2, "example": 1, "def": 2}),
        )
        self.assertNotIn("commentedOut", {item["name"] for item in declarations})
        self.assertNotIn("inString", {item["name"] for item in declarations})
        self.assertTrue(next(item for item in declarations if item["name"] == "realTheorem")["attributeOnSameLine"])
        helper = next(item for item in declarations if item["name"] == "helpers")
        self.assertTrue(helper["private"])
        self.assertEqual(helper["modifiers"], ["private", "noncomputable"])
        self.assertIn("γ?", {item["name"] for item in declarations})

    def test_unclosed_historical_comment_is_visible(self):
        source = "/- unclosed\n- /\ntheorem hidden : True := by trivial\n"
        masked, status = INVENTORY["mask"](source, with_status=True)
        self.assertTrue(status["unclosedBlockComment"])
        self.assertEqual(status["blockCommentDepthAtEof"], 1)
        self.assertEqual(INVENTORY["lexical_declarations"](source), [])
        self.assertTrue(masked.strip() == "")
        radial = (REPO / "eigen/ssz-verwandt/spektral-und-gitter/8e18454b020a/RadialCoverCertificate.lean").read_text()
        _masked, radial_status = INVENTORY["mask"](radial, with_status=True)
        self.assertTrue(radial_status["unclosedBlockComment"])

    def test_multiline_attribute_is_one_declaration_at_keyword_line(self):
        source = "@[simp]\ntheorem attributed : True := by trivial\n"
        declarations = INVENTORY["lexical_declarations"](source)
        self.assertEqual(len(declarations), 1)
        self.assertEqual(declarations[0]["line"], 2)
        self.assertTrue(declarations[0]["hasAttribute"])
        self.assertFalse(declarations[0]["attributeOnSameLine"])
        real = (REPO / "forschung/abdeckung/dossiers/beweisversuche/RH_A11/ZetaPoleFactor.lean").read_text()
        rows = [item for item in INVENTORY["lexical_declarations"](real) if item["name"] == "zetaJ_zero"]
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["line"], 43)

    def test_real_parser_counterexamples(self):
        cases = {
            "projekte/mathverify/Mathverify/GoalTest.lean": (2, 3),
            "projekte/mathverify/Mathverify/Probe.lean": (0, 1),
            "forschung/teile/D016_V17/Grundlagen.lean": (52, 60),
            "forschung/teile/D069_V18/Grundlagen.lean": (30, 42),
            "quellen/zcode-gegenprobe-20261213/korrektur/M1LapseKette.lean": (7, 8),
        }
        for rel, (legacy, lexical) in cases.items():
            with self.subTest(rel=rel):
                source = (REPO / rel).read_text()
                self.assertEqual(len(list(INVENTORY["LEGACY_DECL_RE"].finditer(source))), legacy)
                self.assertEqual(len(INVENTORY["lexical_declarations"](source)), lexical)
        dirty = (REPO / "eigen/ssz-verwandt/abnahme-und-negativtests/6f4ec5a70cf3/DirtyBase.lean").read_text()
        self.assertIn("axiom", {item["kind"] for item in INVENTORY["lexical_declarations"](dirty)})

    def test_classification_separates_external_history_and_authorship_review(self):
        external = INVENTORY["classify"]("third-party/alpoge-sernau-20261125/grh/Basic.lean", None)
        self.assertFalse(external["researchCandidate"])
        self.assertEqual(external["researchClass"], "external-unchanged")
        skeleton = INVENTORY["classify"]("quellen/ssz-vorlagen/SSZ_V25/skelett/Example.lean", None)
        self.assertEqual(skeleton["researchClass"], "own-historical-skeleton")
        self.assertIn("false or formally refuted", skeleton["contentWarning"])
        review = INVENTORY["classify"]("projekte/mathverify/Mathverify/GoalTest.lean", None)
        self.assertTrue(review["authorshipReviewRequired"])
        self.assertIsNone(review.get("verifiedOwnTotal"))

    def test_branch_tree_filter_and_remote_only_blobs(self):
        main = INVENTORY["tree_entries"](REPO, "main")
        self.assertEqual(len(main), 2487)
        remote = INVENTORY["tree_entries"](REPO, "refs/remotes/origin/research/prime-inversion-traversal")
        main_blobs = {blob for blob, _ in main}
        new_paths = sorted(path for blob, path in remote if blob not in main_blobs)
        self.assertEqual(new_paths, [
            "forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1Nichtverschwunden.lean",
            "forschung/mathverify-korrektur/Mathverify/SszItem9Unterbestimmung.lean",
        ])


class EnvironmentExtractorTests(unittest.TestCase):
    def test_audit_covers_every_constant_constructor(self):
        audit = ENVIRONMENT["audit_source"](["PhaseRelations", "AxiomControl"])
        self.assertIn("import Lean\nimport PhaseRelations\nimport AxiomControl\n", audit)
        for constructor in ENVIRONMENT["KIND_BY_CONSTRUCTOR"]:
            self.assertIn(f".{constructor} _", audit)
        self.assertIn("ci.value? true", audit)
        self.assertIn("Lean.collectAxioms n", audit)
        self.assertIn("env.getModuleIdxFor? n == some idx", audit)

    def test_fixed_input_hashes_and_revision_chain(self):
        previous = None
        for version in range(1, 5):
            path = PORTAL / "scripts" / ("lean-environment-pilot-input.json" if version == 1 else f"lean-environment-pilot-input-v{version}.json")
            spec = json.loads(path.read_text())
            self.assertEqual(spec.get("revision", 1), version)
            self.assertEqual(spec["sourceCommit"], "0bf3722a4e9bb07344f3b615fa00cf148182b36c")
            for module in spec["modules"]:
                self.assertEqual(sha(REPO / module["source"]), module["sha256"], module["source"])
                self.assertEqual(Path(module["source"]).stem, module["module"])
            if previous is not None:
                self.assertEqual(spec["supersedes"]["inputSha256"], sha(previous))
            previous = path
        final = json.loads((PORTAL / "scripts/lean-environment-pilot-input-v4.json").read_text())
        self.assertEqual(final["modules"][-1]["source"], "quellen/zcode-gegenprobe-20261213/korrektur/SSZAnalyticTargets.lean")
        self.assertFalse(final["modules"][-1]["warningAsError"])

    def test_public_scripts_do_not_embed_private_paths(self):
        for name in ("repository_inventory.py", "lean_environment_inventory.py"):
            text = (PORTAL / "scripts" / name).read_text()
            for marker in ("/home/", "/root/.", "/tmp/"):
                self.assertNotIn(marker, text, (name, marker))


if __name__ == "__main__":
    unittest.main()
