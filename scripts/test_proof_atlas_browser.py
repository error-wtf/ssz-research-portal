#!/usr/bin/env python3
"""Opt-in Playwright regressions for the live Proof Atlas pages.

Set PROOF_ATLAS_TEST_BASE (for example http://127.0.0.1:46065) to run these
browser checks as part of unittest discovery. Without it they are skipped.
"""
import json
import os
from pathlib import Path
import unittest

try:
    from playwright.sync_api import sync_playwright
except ImportError:  # browser tests are opt-in; unit discovery needs no browser
    sync_playwright = None

BASE = os.environ.get("PROOF_ATLAS_TEST_BASE", "").rstrip("/")
ROOT = Path(__file__).resolve().parent.parent


@unittest.skipUnless(
    BASE and sync_playwright,
    "set PROOF_ATLAS_TEST_BASE and install Playwright to run browser regressions",
)
class ProofAtlasBrowserRegressionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.playwright = sync_playwright().start()
        cls.browser = cls.playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True,
            args=["--no-sandbox"],
        )

    @classmethod
    def tearDownClass(cls):
        cls.browser.close()
        cls.playwright.stop()

    def setUp(self):
        self.context = self.browser.new_context()
        self.page = self.context.new_page()
        self.errors = []
        self.page.on("pageerror", lambda error: self.errors.append(str(error)))

    def tearDown(self):
        self.context.close()

    def open_atlas(self, fragment=""):
        self.page.goto(BASE + "/proof-atlas.html" + fragment, wait_until="domcontentloaded")
        self.page.wait_for_function(
            "document.querySelectorAll('#pa-tbody tr').length > 0", timeout=15000
        )

    def current_player_entries(self):
        payload = json.loads((ROOT / "data/proof-atlas/curation-index.json").read_text(encoding="utf-8"))
        return [entry for entry in payload["items"] if entry.get("current") is True]

    def wait_for_player_count(self, count):
        self.page.wait_for_function(
            "n => document.querySelectorAll('#pl-select option').length === n",
            arg=count,
            timeout=15000,
        )

    def test_main_and_unknown_fragments_render_default_rows(self):
        for fragment in ("#main", "#id=definitely-not-a-declaration", "#legacy-unknown"):
            with self.subTest(fragment=fragment):
                self.open_atlas(fragment)
                self.assertGreater(self.page.locator("#pa-tbody tr").count(), 0)
                self.assertNotIn("Error loading", self.page.locator("#pa-match").inner_text())

    def test_canonical_and_legacy_declaration_links_still_open(self):
        declaration_id = "tick_unit_circle-47e99eaf1e"
        for fragment in ("#id=" + declaration_id, "#" + declaration_id):
            with self.subTest(fragment=fragment):
                self.open_atlas(fragment)
                self.assertIn(
                    "SSZ.V27.tick_unit_circle", self.page.locator("#det-title").inner_text()
                )

    def test_home_accepts_pre_ingest_work_queue_shape(self):
        self.page.route(
            "**/data/proof-atlas/work-queue.json",
            lambda route: route.fulfill(
                status=200,
                content_type="application/json",
                body=json.dumps({"totalDeclarations": 6771, "fieldTotals": {}}),
            ),
        )
        self.page.goto(BASE + "/index.html", wait_until="domcontentloaded")
        self.page.wait_for_function(
            "document.querySelectorAll('.home-atlas-result').length > 0", timeout=15000
        )
        self.assertEqual(self.page.locator("#home-atlas-error").inner_text(), "")
        self.assertIn("0 source steppers", self.page.locator("#home-atlas-honesty").inner_text())

    def test_curated_players_use_live_domains_and_cached_fetches(self):
        requests = []
        self.page.on("request", lambda request: requests.append(request.url))
        self.page.goto(BASE + "/proof-atlas.html", wait_until="domcontentloaded")
        self.wait_for_player_count(len(self.current_player_entries()))
        self.page.wait_for_function(
            "document.querySelectorAll('#pa-tbody tr').length > 0", timeout=15000
        )
        for domain in ("rh", "ssz-v26-v27"):
            suffix = f"/data/proof-atlas/domains/{domain}.json"
            count = sum(url.endswith(suffix) for url in requests)
            self.assertEqual(count, 1, f"{domain} should be fetched once and reused")

    def test_curated_player_rejects_index_hash_that_differs_from_live_domain(self):
        domain_path = ROOT / "data/proof-atlas/domains/ssz-v26-v27.json"
        payload = json.loads(domain_path.read_text(encoding="utf-8"))
        for item in payload["items"]:
            if item.get("id") == "tick_unit_circle-47e99eaf1e":
                item["sha256"] = "ffff000000000000"
                item["fullSourceSha256"] = item["sha256"] + "f" * 48

        def serve_stale_domain(route):
            route.fulfill(status=200, content_type="application/json", body=json.dumps(payload))

        self.page.route("**/data/proof-atlas/domains/ssz-v26-v27.json", serve_stale_domain)
        self.page.goto(BASE + "/proof-atlas.html", wait_until="domcontentloaded")
        expected = len(self.current_player_entries()) - 1
        self.wait_for_player_count(expected)
        self.assertEqual(self.page.locator("#pl-select option").count(), expected)

    def test_badge_requires_worker_flag_not_raw_record_flag(self):
        entries = self.current_player_entries()
        target = next(index for index, entry in enumerate(entries) if entry["derivationVerified"] is True)
        index_path = ROOT / "data/proof-atlas/curation-index.json"
        payload = json.loads(index_path.read_text(encoding="utf-8"))
        for entry in payload["items"]:
            entry["derivationVerified"] = False

        def serve_unverified_index(route):
            route.fulfill(status=200, content_type="application/json", body=json.dumps(payload))

        self.page.route("**/data/proof-atlas/curation-index.json", serve_unverified_index)
        self.page.goto(BASE + "/proof-atlas.html", wait_until="domcontentloaded")
        self.wait_for_player_count(len(entries))
        self.page.locator("#pl-select").select_option(str(target))
        self.assertNotIn("DERIVATION INDEPENDENTLY VERIFIED", self.page.locator("#pl-status").inner_text())
        self.assertIn("REVIEW OPEN", self.page.locator("#pl-status").inner_text())

    def test_all_valid_reviews_are_badged(self):
        entries = self.current_player_entries()
        verified = [index for index, entry in enumerate(entries) if entry["derivationVerified"] is True]
        self.page.goto(BASE + "/proof-atlas.html", wait_until="domcontentloaded")
        self.wait_for_player_count(len(entries))
        for index in verified:
            self.page.locator("#pl-select").select_option(str(index))
            record = json.loads((ROOT / entries[index]["record"]).read_text())
            internal = record["review"].get("reviewType") == "internal-agent"
            expected = "INTERNAL SECOND REVIEW" if internal else "DERIVATION INDEPENDENTLY VERIFIED"
            self.assertIn(expected, self.page.locator("#pl-status").inner_text())

    def test_missing_review_evidence_removes_badge_but_not_player(self):
        entries = self.current_player_entries()
        target = next(
            index for index, entry in enumerate(entries)
            if (entry.get("reviewEvidence") or {}).get("path", "").endswith("v27-four.md")
        )
        self.page.route(
            "**/data/proof-atlas/review/v27-four.md",
            lambda route: route.fulfill(status=404, body="missing"),
        )
        self.page.goto(BASE + "/proof-atlas.html", wait_until="domcontentloaded")
        self.wait_for_player_count(len(entries))
        self.assertEqual(self.page.locator("#pl-select option").count(), len(entries))
        self.page.locator("#pl-select").select_option(str(target))
        self.assertIn("REVIEW OPEN", self.page.locator("#pl-status").inner_text())
        self.assertNotIn(
            "DERIVATION INDEPENDENTLY VERIFIED", self.page.locator("#pl-status").inner_text()
        )

    def test_global_named_nanoda_filter(self):
        self.open_atlas()
        page = self.page
        self.assertEqual(page.input_value("#pa-domain"), "all")
        data = json.loads((ROOT / "data/proof-atlas/manifest.json").read_text())
        indexed = data["indexed"]
        self.assertTrue(page.inner_text("#pa-match").startswith(f"{indexed['declarations']:,} results"))
        page.select_option("#pa-status", "STRENG_NANODA")
        count = sum(d["nanoda"] for d in indexed["byDomain"].values())
        self.assertGreater(count, 0)
        self.assertEqual(page.inner_text("#kpi-nanoda"), f"{count:,}")
        self.assertTrue(page.inner_text("#pa-match").startswith(f"{count:,} results"))
        for domain in ("rh", "ssz-versions"):
            page.select_option("#pa-domain", domain)
            expected = indexed["byDomain"][domain]["nanoda"]
            self.assertTrue(page.inner_text("#pa-match").startswith(f"{expected:,} results"))
        page.select_option("#pa-domain", "all")
        page.fill("#pa-search", "GreenDualEnergy.lean")
        page.locator("#pa-tbody tr").first.click()
        self.assertIn("GREEN_DUAL_ENERGY_NANODA_REPORT.json", page.locator("#det-meta a").get_attribute("href"))
        page.select_option("#pa-kind", "def")
        self.assertEqual(page.locator("#pa-tbody tr").count(), 0)
        self.assertEqual(self.errors, [])

    def test_no_browser_page_errors(self):
        self.open_atlas()
        self.assertEqual(self.errors, [])


if __name__ == "__main__":
    unittest.main()
