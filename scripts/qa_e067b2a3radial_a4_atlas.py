#!/usr/bin/env python3
"""Proofs -> Atlas -> individual E067B2A3Radial.a4 deep-link QA."""
from __future__ import annotations

import json
import os
from pathlib import Path
import sys
from urllib.parse import urlsplit

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
UNIT = "a4-d8afd8733f"
NAME = "E067B2A3Radial.a4"
PAGE_REL = "proofs/e067b2a3radial-a4.html"


def field(text, key):
    prefix = key + " ="
    for line in text.splitlines():
        if line.startswith(prefix):
            return line[len(prefix):].strip().split()[0]
    return None


def main() -> int:
    if len(sys.argv) != 3:
        print("usage: qa_e067b2a3radial_a4_atlas.py BASE_URL OUT_DIR", file=sys.stderr)
        return 2
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"unit": UNIT, "mode": "atlas-deep-link", "base": base,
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
        check("proofs link exists", count >= 1, count)
        first_href = links.first.get_attribute("href") if count else ""
        check("proofs link target with detail anchor", bool(first_href) and PAGE_REL in first_href and "theorem-detail" in first_href, first_href)

        atlas = context.new_page()
        atlas.on("console", lambda m: report["consoleErrors"].append("atlas: " + m.text) if m.type == "error" else None)
        atlas.on("pageerror", lambda e: report["pageErrors"].append("atlas: " + str(e)))
        atlas.on("response", lambda r: report["responseErrors"].append(f"atlas {r.status} {r.url}") if r.status >= 400 else None)
        atlas.goto(f"{base}/proof-atlas.html#id={UNIT}", wait_until="networkidle")
        body = atlas.locator("body").inner_text()
        fragment = atlas.evaluate("location.hash")
        check("atlas deep link resolves exact declaration", fragment == f"#id={UNIT}" and NAME in body,
              {"fragment": fragment, "namePresent": NAME in body})
        individual = atlas.locator(f'a[href*="{PAGE_REL}"]')
        individual_count = individual.count()
        check("atlas deep link has individual page link", individual_count >= 1, individual_count)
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
        check("deep link lands on exact individual definition", path.endswith("/" + PAGE_REL) and heading == NAME,
              {"url": landed.url, "heading": heading})
        landed.click("#a4-next")
        check("deep link construction player advances", landed.inner_text("#a4-step-count") == "Schritt 2/5", landed.inner_text("#a4-step-count"))
        landed.locator('[data-a4-preset="unit"]').click()
        calc = landed.inner_text("#a4-calc")
        check("deep link mathematical interaction works", field(calc, "a4") == "0.5" and field(calc, "altered_without_div_two") == "1" and field(calc, "altered_residual") == "-0.5", calc)
        landed.screenshot(path=str(out / "landed.png"), full_page=True)
        report["screenshots"].append("landed.png")
        check("no console errors", not report["consoleErrors"], report["consoleErrors"])
        check("no page errors", not report["pageErrors"], report["pageErrors"])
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
