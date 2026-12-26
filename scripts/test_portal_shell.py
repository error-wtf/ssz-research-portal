#!/usr/bin/env python3
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import sys
import unittest
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from portal_shell import _inline_scripts, _structural_html, ensure_main_closed, migrate_html  # noqa: E402

QA = ROOT / "data/proof-atlas/qa/portal-shell-migration"
BASELINE = QA / "pre-migration"
BASELINE_PAGE_COUNT = 37
ADDED_PAGES = frozenset({"proofs/rh-exp-bound-small.html", "proofs/rh-energy-reduction.html", "proofs/rh-weighted-split.html", "proofs/e067b2a3radial-a4.html", "proofs/xi-phase-a-derivative.html", "proofs/xi-phase-a-second.html", "proofs/xi-phase-p-derivative.html", "proofs/xi-phase-laguerre-boundary.html", "proofs/xi-phase-laguerre-limit.html", "proofs/chebyshev-ramp-a-ramp.html"})
BASELINE_BUILDER_COUNT = 12
ADDED_BUILDERS = frozenset({"build_rh_exp_bound_small_page.py", "build_rh_energy_reduction_page.py", "build_rh_weighted_split_page.py", "build_e067b2a3radial_a4_page.py", "build_xi_phase_a_derivative_page.py", "build_xi_phase_a_second_page.py", "build_xi_phase_p_derivative_page.py", "build_xi_phase_laguerre_boundary_page.py", "build_xi_phase_laguerre_limit_page.py", "build_chebyshev_ramp_a_ramp_page.py"})
MAIN_RE = re.compile(r"<main(?:\s[^>]*)?>(.*?)</main\s*>", re.DOTALL)
THEME_MANIFEST = ROOT / "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/theme-delta/manifest.json"
FAVICON_MANIFEST = ROOT / "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/favicon-delta/manifest.json"
FAVICON_ICON = '<link rel="icon" href="favicon.ico">'
THEME_STATIC_BACKGROUND_RE = re.compile(r'<rect class="plot-background" x="0" y="0" width="\d+" height="\d+"/>\n?')
THEME_DYNAMIC_BACKGROUND = "    svg.appendChild(el('rect',{x:0,y:0,width:'100%',height:'100%',class:'plot-background'}));\n"


def without_declared_theme_delta(text: str) -> str:
    """Remove only the exact presentational additions declared in the manifest."""
    return (THEME_STATIC_BACKGROUND_RE.sub("", text)
            .replace(THEME_DYNAMIC_BACKGROUND, "")
            .replace('class="label on-bar"', 'class="label"'))


def move_favicon_to_head(text: str, mode: str) -> str:
    """Reproduce only the declared favicon move, including its newline variant."""
    if text.count(FAVICON_ICON) != 1:
        raise AssertionError("expected exactly one existing favicon link")
    removed = text.replace(FAVICON_ICON + ("\n" if mode == "icon-newline" else ""), "", 1)
    return removed.replace('<link rel="stylesheet"', FAVICON_ICON + '<link rel="stylesheet"', 1)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def local_links(page: str, path: Path) -> set[str]:
    result = set()
    for value in re.findall(r"(?:href|src)=\"([^\"]+)\"", page):
        if value.startswith(("https:", "http:", "mailto:", "data:", "#", "//")):
            continue
        target = unquote(value.split("#", 1)[0].split("?", 1)[0])
        if not target:
            continue
        resolved = (path.parent / target).resolve()
        try:
            resolved.relative_to(ROOT)
        except ValueError:
            continue
        if not resolved.exists():
            result.add(value)
    return result


class PortalShellFixtureTest(unittest.TestCase):
    def setUp(self):
        self.source = '''<html lang="de"><head><meta charset="utf-8"><title>Test</title><link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head><body><main>
<header><h1><code>endpoint_C_positive</code></h1><p>EndpointBounds.lean:18</p></header><section class="panel"><p class="formula">C&gt;0</p></section>
</main><script>window.__payload = 42;</script></body></html>'''

    def test_native_shell_preserves_payload_and_is_idempotent(self):
        output = ROOT / "proofs/rh-endpoint-c-positive.html"
        result = migrate_html(self.source, ROOT, output)
        self.assertTrue(result.startswith("<!doctype html>"))
        self.assertIn("Riemann &amp; Zahlentheorie", result)
        self.assertIn("EndpointBounds.lean", result)
        self.assertIn("window.__payload = 42;", result)
        self.assertEqual(result.count('class="site-nav"'), 1)
        self.assertEqual(result.count('<footer class="footer">'), 1)
        self.assertEqual(migrate_html(result, ROOT, output), result)

    def test_deep_paths_use_the_correct_number_of_parent_segments(self):
        output = ROOT / "proofs/rh/example/index.html"
        result = migrate_html(self.source, ROOT, output)
        self.assertIn('href="../../../assets/css/site.css', result)
        self.assertIn('href="../../../index.html">Overview', result)
        self.assertIn('src="../../../assets/js/site.js', result)

    def test_legacy_unclosed_main_is_normalized_at_body_close_without_splitting_scripts(self):
        source = self.source.replace("</main><script>", "<script>")
        result = migrate_html(source, ROOT, ROOT / "proofs/rh-endpoint-c-positive.html")
        self.assertLess(result.index("window.__payload"), result.index("</main>"))
        self.assertLess(result.index("</main>"), result.index("</body>"))
        self.assertIn("window.__payload = 42;", result)

    def test_main_like_text_in_scripts_and_comments_is_not_document_structure(self):
        source = self.source.replace(
            "</main><script>window.__payload = 42;</script>",
            '<script>window.__payload = 42; const example = "</main>";</script><!-- </main> -->',
        )
        result = migrate_html(source, ROOT, ROOT / "proofs/rh-endpoint-c-positive.html")
        actual_main_close = result.rindex("</main>")
        self.assertLess(result.index("window.__payload"), actual_main_close)
        self.assertLess(actual_main_close, result.index('<footer class="footer">'))
        self.assertLess(result.index('<footer class="footer">'), result.index("</body>"))
        self.assertIn('const example = "</main>";', result)
        self.assertIn("<!-- </main> -->", result)
        self.assertEqual(migrate_html(result, ROOT, ROOT / "proofs/rh-endpoint-c-positive.html"), result)

    def test_intervening_external_script_is_rejected_instead_of_deleted(self):
        source = self.source.replace(
            "<body><main>",
            '<body><script src="../assets/js/early.js"></script><main>',
        )
        with self.assertRaisesRegex(ValueError, "refusing to delete"):
            migrate_html(source, ROOT, ROOT / "proofs/rh-endpoint-c-positive.html")


class PortalShellArtifactTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.baseline = load(BASELINE / "baseline.json")
        cls.migration = load(QA / "report.json")
        cls.idempotence = load(QA / "idempotence.json")
        cls.migration_rows = {row["path"]: row for row in cls.migration["pages"]}
        cls.idempotence_rows = {row["path"]: row for row in cls.idempotence["pages"]}

    def test_baseline_and_migration_cover_all_37_baseline_pages_plus_explicit_additions(self):
        self.assertEqual(self.baseline["pageCount"], BASELINE_PAGE_COUNT)
        self.assertEqual(self.migration["pageCount"], BASELINE_PAGE_COUNT)
        self.assertEqual(self.migration["mainClosureNormalizedCount"], 13)
        self.assertTrue(self.migration["ok"])
        self.assertTrue(self.idempotence["ok"])
        self.assertEqual(self.idempotence["pageCount"], BASELINE_PAGE_COUNT)
        current_pages = {path.relative_to(ROOT).as_posix() for path in (ROOT / "proofs").rglob("*.html")}
        baseline_pages = {row["path"] for row in self.baseline["pages"]}
        self.assertEqual(current_pages, baseline_pages | ADDED_PAGES)
        self.assertEqual(len(current_pages), BASELINE_PAGE_COUNT + len(ADDED_PAGES))

    def test_every_original_payload_and_inline_calculator_is_preserved(self):
        theme_manifest = load(THEME_MANIFEST)
        theme_pages = theme_manifest["pages"]
        self.assertTrue(set(theme_pages).issubset({row["path"] for row in self.baseline["pages"]} | ADDED_PAGES))
        for entry in theme_pages.values():
            self.assertTrue(set(entry["changes"]).issubset(set(theme_manifest["allowedPageChanges"])))
        theme_report_path = ROOT / theme_manifest["themeReport"]["path"]
        theme_report = load(theme_report_path)
        self.assertEqual(sha(theme_report_path), theme_manifest["themeReport"]["sha256"])
        self.assertTrue(theme_report["ok"])
        self.assertEqual(theme_report["pageCount"], 72)
        self.assertEqual(theme_report["checkCount"], 970)
        self.assertEqual(theme_report["failedChecks"], [])
        self.assertEqual(theme_report["failedContrasts"], [])
        for row in self.baseline["pages"]:
            rel = row["path"]
            with self.subTest(page=rel):
                original_path = BASELINE / rel
                current_path = ROOT / rel
                self.assertEqual(sha(original_path), row["sha256"])
                self.assertEqual(self.migration_rows[rel]["sourceSha256"], row["sha256"])
                original = ensure_main_closed(original_path.read_text(encoding="utf-8"))
                current = current_path.read_text(encoding="utf-8")
                original_main = MAIN_RE.search(_structural_html(original))
                current_main = MAIN_RE.search(_structural_html(current))
                self.assertIsNotNone(original_main)
                self.assertIsNotNone(current_main)
                original_payload = original[original_main.start(1):original_main.end(1)]
                current_payload = current[current_main.start(1):current_main.end(1)]
                current_scripts = _inline_scripts(current)
                expected_payload = original_payload
                if rel == "proofs/totderiv-a4.html":
                    revalidation = load(QA.parent / "portal-shell-builders/totderiv-head-revalidation.json")
                    self.assertTrue(revalidation["ok"])
                    self.assertTrue(revalidation["byteTransformVerified"])
                    self.assertEqual(revalidation["onlyChange"], "2dc7467 -> 0bf3722 in six displayed head references")
                    expected_payload = expected_payload.replace("2dc7467", "0bf3722")
                if rel in theme_pages:
                    entry = theme_pages[rel]
                    self.assertEqual(entry["beforeSha256"], self.idempotence_rows[rel]["sha256"])
                    current_payload = without_declared_theme_delta(current_payload)
                    current_scripts = [without_declared_theme_delta(script) for script in current_scripts]
                    expected_current_sha = entry["afterSha256"]
                else:
                    expected_current_sha = self.idempotence_rows[rel]["sha256"]
                self.assertTrue(current_payload.endswith(expected_payload))
                self.assertEqual(current_scripts, _inline_scripts(original))
                self.assertEqual(sha(current_path), expected_current_sha)

    def test_declared_theme_delta_is_full_file_reversible(self):
        manifest = load(THEME_MANIFEST)
        before_root = THEME_MANIFEST.parent / "before"
        self.assertEqual(set(manifest["pages"]), {path.relative_to(before_root).as_posix() for path in before_root.rglob("*.html")})
        for rel, entry in manifest["pages"].items():
            with self.subTest(page=rel):
                before_path = THEME_MANIFEST.parent / "before" / rel
                current_path = ROOT / rel
                before = before_path.read_text(encoding="utf-8")
                current = current_path.read_text(encoding="utf-8")
                self.assertEqual(sha(before_path), entry["beforeSha256"])
                self.assertEqual(sha(current_path), entry["afterSha256"])
                self.assertEqual(without_declared_theme_delta(current), before)

    def test_favicon_delta_is_exact_head_move_and_all_pages_have_head_icons(self):
        manifest = load(FAVICON_MANIFEST)
        for rel, entry in manifest["files"].items():
            with self.subTest(page=rel):
                before_path = ROOT / entry["beforeCopy"]
                before = before_path.read_text(encoding="utf-8")
                current_path = ROOT / rel
                self.assertEqual(sha(before_path), entry["beforeSha256"])
                self.assertEqual(sha(current_path), entry["afterSha256"])
                self.assertEqual(move_favicon_to_head(before, entry["reconstructionMode"]), current_path.read_text(encoding="utf-8"))
        pages = sorted(ROOT.glob("*.html")) + sorted((ROOT / "proofs").rglob("*.html"))
        self.assertEqual(len(pages), 77)
        for path in pages:
            with self.subTest(page=path.relative_to(ROOT).as_posix()):
                text = path.read_text(encoding="utf-8")
                head, remainder = text.split("</head>", 1)
                prefix = "../" * len(path.parent.relative_to(ROOT).parts)
                icon = f'<link rel="icon" href="{prefix}favicon.ico">'
                self.assertEqual(head.count(icon), 1)
                self.assertEqual(text.count('rel="icon"'), 1)
                self.assertNotIn('rel="icon"', remainder)
        post = load(ROOT / manifest["reports"]["localPostFix"]["path"])
        self.assertTrue(post["ok"])
        self.assertEqual(post["pageCount"], 72)
        self.assertEqual(post["checkCount"], 970)
        self.assertEqual(sha(ROOT / manifest["reports"]["localPostFix"]["path"]), manifest["reports"]["localPostFix"]["sha256"])
        preserved = ROOT / manifest["reports"]["publicPreFix404"]["preservedCopy"]
        self.assertEqual(sha(preserved), manifest["reports"]["publicPreFix404"]["sha256"])
        theme_manifest = load(THEME_MANIFEST)
        full03 = ROOT / theme_manifest["themeReport"]["path"]
        self.assertEqual(sha(full03), theme_manifest["themeReport"]["sha256"])

    def test_every_page_has_one_native_shell_and_no_competing_design(self):
        for path in sorted((ROOT / "proofs").rglob("*.html")):
            with self.subTest(page=path.name):
                page = path.read_text(encoding="utf-8")
                self.assertEqual(page.count('class="site-nav"'), 1)
                self.assertEqual(page.count('class="breadcrumbs small"'), 1)
                self.assertEqual(page.count('<footer class="footer">'), 1)
                self.assertEqual(page.count("data-no-generated-explanation"), 1)
                self.assertEqual(page.count("assets/css/site.css"), 1)
                self.assertEqual(page.count("assets/css/proof-page.css"), 1)
                self.assertEqual(page.count("assets/js/site.js"), 1)
                self.assertEqual(page.count("assets/js/mathjax-config.js"), 1)
                self.assertEqual(page.count("assets/vendor/mathjax/tex-svg.js"), 1)
                self.assertEqual(page.count("assets/js/proof-page.js"), 1)
                self.assertNotIn(":root{color-scheme:light dark", page)
                self.assertIsNone(re.search(r"/[h]ome/|/[r]oot/|/[t]mp/", page))

    def test_migration_introduces_no_new_missing_local_link(self):
        for row in self.baseline["pages"]:
            rel = row["path"]
            with self.subTest(page=rel):
                path = ROOT / rel
                before = local_links((BASELINE / rel).read_text(encoding="utf-8"), path)
                after = local_links(path.read_text(encoding="utf-8"), path)
                self.assertEqual(after - before, set())
                for required in ("../assets/css/site.css", "../assets/css/proof-page.css", "../assets/js/site.js", "../index.html", "../proofs.html", "../proof-atlas.html", "../euler-controller.html", "../theory.html", "../tests.html", "../repositories.html", "../reproducibility.html", "../SCIENTIFIC_SCOPE.md", "../CONFLICT_REPORT.md"):
                    self.assertFalse((path.parent / required).resolve().exists() is False, required)

    def test_review_regressions_have_explicit_css_and_navigation_guards(self):
        css = (ROOT / "assets/css/proof-page.css").read_text(encoding="utf-8")
        for needle in ("display: block;", "white-space: normal;", "padding: 0;", "background: transparent;", "position: static;", ".proof-detail .node", ".proof-detail .edge", "color: var(--proof-accent);"):
            self.assertIn(needle, css)
        site_js = (ROOT / "assets/js/site.js").read_text(encoding="utf-8")
        self.assertIn('link("proof-atlas.html","Proof Atlas")', site_js)
        self.assertIn('link("euler-controller.html","Euler Controller")', site_js)
        self.assertIn("const assetMarker = \"/assets/js/\"", site_js)
        shell = (ROOT / "scripts/portal_shell.py").read_text(encoding="utf-8")
        self.assertIn("Never split at an inline script", shell)
        self.assertIn('page.count("</head>") != 1', shell)

    def test_all_existing_page_builders_apply_the_shell(self):
        builders = [path for path in (ROOT / "scripts").glob("build_*page.py") if "proof-page.css" in path.read_text(encoding="utf-8")]
        builder_names = {path.name for path in builders}
        self.assertEqual(len(builders), BASELINE_BUILDER_COUNT + len(ADDED_BUILDERS))
        self.assertTrue(ADDED_BUILDERS.issubset(builder_names))
        for path in builders:
            with self.subTest(builder=path.name):
                text = path.read_text(encoding="utf-8")
                migrates = "from portal_shell import migrate_html" in text and "migrate_html(page, ROOT, OUT)" in text
                native_output = "data-portal-shell=" in text and "data-no-generated-explanation" in text
                self.assertTrue(migrates or native_output, "builder neither migrates nor emits the native shell")


if __name__ == "__main__":
    unittest.main()
