#!/usr/bin/env python3
"""Every top-level portal page declares a favicon link and a description in its head.

Without the favicon link desktop browsers request /favicon.ico at the host root, which answers
404 on a project pages site (observed in the browser console of the V31 pages on 2026-12-27).
The failure is reported per page so that a new generator without head_meta is caught by CI.
"""
from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import portal_shell  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
# sektoren.html comes from build_sektoren.py, which needs a separate pinned checkout; it declares
# the favicon but no description yet. Every other top-level page must declare both.
WITHOUT_DESCRIPTION = {"sektoren.html"}


class PageHeadTests(unittest.TestCase):
    def pages(self):
        return sorted(p for p in ROOT.glob("*.html"))

    def test_pages_found(self):
        self.assertGreaterEqual(len(self.pages()), 40)

    def test_every_page_declares_favicon_viewport_and_language(self):
        for path in self.pages():
            text = path.read_text(encoding="utf-8")
            head = text.split("</head>", 1)[0]
            with self.subTest(page=path.name):
                self.assertTrue(text.lstrip().lower().startswith("<!doctype html>"))
                self.assertIn('<html lang="', text[:300])
                self.assertIn('<meta name="viewport"', head)
                self.assertRegex(head, r'<link rel="(?:icon|shortcut icon)" href="[^"]*favicon\.(?:ico|svg)"')

    def test_every_page_declares_a_description(self):
        missing = []
        for path in self.pages():
            if path.name in WITHOUT_DESCRIPTION:
                continue
            head = path.read_text(encoding="utf-8").split("</head>", 1)[0]
            match = re.search(r'<meta name="description" content="([^"]*)"', head)
            if not match or len(match.group(1).strip()) < 40:
                missing.append(path.name)
        self.assertEqual(missing, [], "pages without a meta description")

    def test_description_appears_exactly_once_per_page(self):
        for path in self.pages():
            head = path.read_text(encoding="utf-8").split("</head>", 1)[0]
            with self.subTest(page=path.name):
                self.assertLessEqual(head.count('<meta name="description"'), 1)

    def test_head_meta_escapes_quotes_and_keeps_the_favicon_relative(self):
        out = portal_shell.head_meta("../", 'Ein "Test" mit <Winkel> & Kaufmannsund')
        self.assertIn('<meta name="description" content="Ein &quot;Test&quot; mit &lt;Winkel&gt; &amp; Kaufmannsund">', out)
        self.assertIn('<link rel="icon" href="../favicon.ico">', out)
        self.assertNotIn('<Winkel>', out.split('<link', 1)[0])

    def test_generated_heads_carry_description_then_icon_then_assets(self):
        # build_v31.py and build_pdf_archive.py join the title and the assets on one line,
        # build_v27.py .. build_v30.py put every head element on its own line.
        v31 = (ROOT / "ssz-v31.html").read_text(encoding="utf-8").split("</head>", 1)[0]
        self.assertIn('<title>SSZ V31 · Plateauenergie und gravitativer Grenzzustand</title>'
                      '<meta name="description" content="SSZ V31: In Lean bewiesen', v31)
        self.assertIn('\n<link rel="icon" href="favicon.ico"><link rel="stylesheet" href="assets/css/site.css', v31)
        v30 = (ROOT / "ssz-v30.html").read_text(encoding="utf-8").split("</head>", 1)[0]
        self.assertIn('<title>SSZ V30 · Lokale Masse und gewichtete Konzentration</title>\n'
                      '<meta name="description" content="SSZ V30 beweist', v30)
        self.assertIn('\n<link rel="icon" href="favicon.ico">\n<link rel="stylesheet" href="assets/css/site.css', v30)


if __name__ == "__main__":
    unittest.main()
