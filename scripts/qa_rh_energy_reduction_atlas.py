#!/usr/bin/env python3
"""Public Proofs -> Atlas -> individual energy_reduction deep-link QA."""
from __future__ import annotations

import json
import os
from pathlib import Path
import sys
from urllib.parse import urlsplit

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
UNIT = "energy_reduction-1aed8cb6e3"
PAGE_REL = "proofs/rh-energy-reduction.html"


def main() -> int:
    if len(sys.argv) != 3:
        print("usage: qa_rh_energy_reduction_atlas.py BASE_URL OUT_DIR", file=sys.stderr)
        return 2
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"unit": UNIT, "mode": "public-c2-atlas-deep-link", "base": base,
              "checks": [], "consoleErrors": [], "pageErrors": [], "responseErrors": [],
              "screenshots": [], "ok": False}

    def check(name: str, condition: bool, detail: object = "") -> None:
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)[:800]})

    with sync_playwright() as p:
        browser = p.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
                                    headless=True, args=["--no-sandbox"])
        context = browser.new_context(viewport={"width": 1440, "height": 1000})
        proofs = context.new_page()
        proofs.on("console", lambda m: report["consoleErrors"].append("proofs: " + m.text) if m.type == "error" else None)
        proofs.on("pageerror", lambda e: report["pageErrors"].append("proofs: " + str(e)))
        proofs.on("response", lambda r: report["responseErrors"].append(f"proofs {r.status} {r.url}") if r.status >= 400 else None)
        proofs.goto(f"{base}/proofs.html", wait_until="networkidle")
        links = proofs.locator(f'a[href*="{PAGE_REL}"]')
        count = links.count()
        check("public proofs link exists", count >= 1, count)
        first_href = links.first.get_attribute("href") if count else ""
        check("public proofs link target", bool(first_href) and PAGE_REL in first_href
              and "theorem-detail" in first_href, first_href)

        atlas = context.new_page()
        atlas.on("console", lambda m: report["consoleErrors"].append("atlas: " + m.text) if m.type == "error" else None)
        atlas.on("pageerror", lambda e: report["pageErrors"].append("atlas: " + str(e)))
        atlas.on("response", lambda r: report["responseErrors"].append(f"atlas {r.status} {r.url}") if r.status >= 400 else None)
        atlas.goto(f"{base}/proof-atlas.html#id={UNIT}", wait_until="networkidle")
        body = atlas.locator("body").inner_text()
        fragment = atlas.evaluate("location.hash")
        check("atlas deep link resolves declaration", fragment == f"#id={UNIT}" and "energy_reduction" in body,
              {"fragment": fragment, "declarationNamePresent": "energy_reduction" in body})
        individual = atlas.locator(f'a[href*="{PAGE_REL}"]')
        individual_count = individual.count()
        check("atlas deep link has individual page link", individual_count >= 1, individual_count)
        check("atlas no page errors", not report["pageErrors"], report["pageErrors"])
        atlas.screenshot(path=str(out / "atlas.png"), full_page=True)
        report["screenshots"].append("atlas.png")

        link = individual.first
        target = link.get_attribute("target")
        if target == "_blank":
            with context.expect_page() as opened:
                link.click()
            landed = opened.value
        else:
            landed = atlas
            link.click()
        landed.wait_for_load_state("networkidle")
        landed.on("console", lambda m: report["consoleErrors"].append("landed: " + m.text) if m.type == "error" else None)
        landed.on("pageerror", lambda e: report["pageErrors"].append("landed: " + str(e)))
        landed.on("response", lambda r: report["responseErrors"].append(f"landed {r.status} {r.url}") if r.status >= 400 else None)
        path = urlsplit(landed.url).path
        heading = landed.locator("#theorem-detail h1 code").inner_text()
        check("deep link lands on individual theorem", path.endswith("/" + PAGE_REL) and heading == "energy_reduction",
              {"url": landed.url, "heading": heading})
        landed.click("#energy-next")
        landed.locator("#energy-a").fill("4")
        landed.locator("#energy-a").dispatch_event("input")
        check("deep link interaction works", landed.inner_text("#energy-step-count") == "Schritt 2/3"
              and landed.inner_text("#energy-product") == "12"
              and landed.inner_text("#energy-residual") == "-132",
              {"step": landed.inner_text("#energy-step-count"), "product": landed.inner_text("#energy-product"),
               "residual": landed.inner_text("#energy-residual")})
        landed.screenshot(path=str(out / "landed.png"), full_page=True)
        report["screenshots"].append("landed.png")
        check("no console errors", not report["consoleErrors"], report["consoleErrors"])
        check("no response errors", not report["responseErrors"], report["responseErrors"])
        browser.close()

    report["passed"] = sum(1 for row in report["checks"] if row["ok"])
    report["total"] = len(report["checks"])
    report["ok"] = all(row["ok"] for row in report["checks"]) and not report["pageErrors"]
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"ATLAS QA {'OK' if report['ok'] else 'FAILED'} {report['passed']}/{report['total']} report={out / 'report.json'}")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
