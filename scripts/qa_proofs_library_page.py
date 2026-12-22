#!/usr/bin/env python3
"""Browser and static checks for the Proof Library page (proofs.html) and the
'Proofs' navigation item across all root pages.

Usage: python3 scripts/qa_proofs_library_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal). OUT_DIR receives report.json
and screenshots. Exit code 0 only if every check passes.
"""
import json
import os
import re
import sys
from pathlib import Path

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
PAGE_REL = "proofs.html"

report = {"base": "", "checks": [], "consoleErrors": [], "pageErrors": [],
          "responseErrors": [], "screenshots": [], "samplePageErrors": [], "ok": False}
_failures = []


def check(name, ok, detail=""):
    report["checks"].append({"name": name, "ok": bool(ok), "detail": str(detail)[:300]})
    if not ok:
        _failures.append(name)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else f"  → {detail}"))


def wire(page, label):
    page.on("console", lambda msg: report["consoleErrors"].append(f"{label}: {msg.type}: {msg.text}")
            if msg.type == "error" else None)
    page.on("pageerror", lambda err: report["pageErrors"].append(f"{label}: {err}"))
    page.on("response", lambda r: report["responseErrors"].append(f"{label}: {r.status} {r.url}")
            if r.status >= 400 else None)


def wire_sample(page, label):
    """Sample pages may carry pre-existing console/page errors (verified against
    the public deployment); record them informationally, not as failures."""
    page.on("console", lambda msg: report["samplePageErrors"].append(f"{label}: console: {msg.text[:120]}")
            if msg.type == "error" else None)
    page.on("pageerror", lambda err: report["samplePageErrors"].append(f"{label}: pageerror: {str(err)[:120]}"))


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report["base"] = base

    # ---------- static checks ----------
    page_path = ROOT / PAGE_REL
    check("proofs.html exists", page_path.is_file())
    text = page_path.read_text(encoding="utf-8")
    check("no soft hyphens in proofs.html", "\u00ad" not in text)
    check("no absolute local paths in proofs.html",
          not re.search(r"/[h]ome/", text) and not re.search(r"/[t]mp/", text)
          and not re.search(r"/[r]oot/", text))
    check("no cyrillic in proofs.html",
          not any(0x400 <= ord(ch) <= 0x4FF for ch in text))
    check("no CJK in proofs.html",
          not any(0x4E00 <= ord(ch) <= 0x9FFF or 0x3040 <= ord(ch) <= 0x30FF
                  or 0xAC00 <= ord(ch) <= 0xD7AF for ch in text))
    check("Proofs nav anchor carries aria-current on proofs.html",
          re.search(r'<a href="proofs\.html" aria-current="page">Proofs</a>', text) is not None)
    check("proofs.html reuses proof-atlas-utils.js (PAUtils)",
          "proof-atlas-utils.js" in text)
    check("proofs.html loads the shared atlas data files",
          all(s in text for s in ["data/proof-atlas/manifest.json",
                                  "data/proof-atlas/work-queue.json",
                                  "data/proof-atlas/curation-index.json",
                                  "data/proof-atlas/open-obligations.json",
                                  "data/proof-atlas/domains/"]))

    root_pages = sorted(p for p in ROOT.glob("*.html"))
    check("30 root pages present", len(root_pages) == 30, len(root_pages))
    bad_nav = []
    for p in root_pages:
        t = p.read_text(encoding="utf-8")
        n = len(re.findall(r'href="proofs\.html"', t))
        if n < 1:
            bad_nav.append(f"{p.name}:{n}")
    check("every root page links to proofs.html (>=1)", not bad_nav, bad_nav)

    curated = json.loads((ROOT / "data/proof-atlas/curation-index.json").read_text(encoding="utf-8"))
    missing = [it.get("detailPage", {}).get("path") for it in curated.get("items", [])
               if not (ROOT / str(it.get("detailPage", {}).get("path", ""))).is_file()]
    check("all curated detailPage targets exist", not missing, missing)
    check("curation-index has 22 items", len(curated.get("items", [])) == 22,
          len(curated.get("items", [])))

    # ---------- browser checks ----------
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"],
        )
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "desktop")
        page.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        try:
            page.wait_for_function(
                "document.getElementById('pl-stat-indexed') && "
                "document.getElementById('pl-stat-indexed').textContent !== '—'",
                timeout=45000)
        except Exception as exc:  # noqa: BLE001
            check("stats render (wait)", False, str(exc)[:200])
        check("stats: indexed declarations rendered",
              page.locator("#pl-stat-indexed").inner_text() not in ("—", ""),
              page.locator("#pl-stat-indexed").inner_text())
        check("stats: indexed count is 6.771",
              page.locator("#pl-stat-indexed").inner_text().replace(".", "") == "6771",
              page.locator("#pl-stat-indexed").inner_text())
        check("stats: curated 14/14 rendered",
              "22" in page.locator("#pl-stat-curated").inner_text(),
              page.locator("#pl-stat-curated").inner_text())
        check("stats: commit rendered from manifest",
              "91657a9" in page.locator("#pl-commit").inner_text(),
              page.locator("#pl-commit").inner_text())
        check("stats: domain count rh rendered",
              page.locator("#pl-dom-rh").inner_text().replace(".", "") == "971",
              page.locator("#pl-dom-rh").inner_text())
        check("stats: open obligations rendered",
              page.locator("#pl-stat-open").inner_text() not in ("—", ""),
              page.locator("#pl-stat-open").inner_text())
        check("levels: automatic steppers counted separately",
              page.locator("#pl-lvl-steppers").inner_text() not in ("—", ""),
              page.locator("#pl-lvl-steppers").inner_text())

        nav_proofs = page.locator('.nav-links a[href="proofs.html"]')
        check("nav: Proofs link visible on proofs.html", nav_proofs.count() == 1)
        check("nav: Proofs link marked aria-current",
              nav_proofs.first.get_attribute("aria-current") == "page")

        curated_cards = page.locator("#pl-curated .pl-card")
        check("curated gallery renders 22 cards", curated_cards.count() == 22,
              curated_cards.count())
        first_href = curated_cards.first.locator("a").first.get_attribute("href") or ""
        check("curated card links into proofs/", first_href.startswith("proofs/"), first_href)

        open_items = page.locator("#pl-open-list .pl-ob")
        check("open obligations render 6 items", open_items.count() == 6, open_items.count())
        check("open obligations carry OPEN badge",
              page.locator("#pl-open-list .pl-badge.open").count() >= 6)

        # search
        page.fill("#pl-q", "a3_eq_closed")
        try:
            page.wait_for_selector("#pl-results tr", timeout=90000)
        except Exception as exc:  # noqa: BLE001
            check("search renders results (wait)", False, str(exc)[:200])
        rows = page.locator("#pl-results tr")
        check("search 'a3_eq_closed' renders results", rows.count() > 0, rows.count())
        body = page.locator("#pl-results").inner_text()
        check("search results include curated Einzelseite link", "Einzelseite" in body)
        check("search results include Atlas deep link", "Atlas" in body)
        check("search results include GitHub source link", "Quelle" in body)
        check("search status reports hits",
              "Treffer" in (page.locator("#pl-search-status").inner_text()),
              page.locator("#pl-search-status").inner_text())

        page.fill("#pl-q", "mertens")
        page.select_option("#pl-domain", "rh")
        page.wait_for_timeout(2500)
        dom_body = page.locator("#pl-results").inner_text()
        check("domain filter rh restricts results",
              "Riemann" in dom_body and "SSZ" not in dom_body.replace("Riemann & Zahlentheorie", ""),
              dom_body[:200])

        page.screenshot(path=str(out / "proofs-library-desktop.png"), full_page=False)
        report["screenshots"].append("proofs-library-desktop.png")

        # nav sample pages
        for sample in ["index.html", "theory.html", "metric.html", "euler-controller.html",
                       "proof-atlas.html", "evidence.html"]:
            p2 = browser.new_page(viewport={"width": 1440, "height": 900})
            wire_sample(p2, sample)
            p2.goto(base + "/" + sample, wait_until="domcontentloaded", timeout=60000)
            p2.wait_for_timeout(800)
            n = p2.locator('a[href="proofs.html"]').count()
            check(f"nav sample {sample}: Proofs link present", n >= 1, n)
            p2.close()

        # mobile
        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(2500)
        overflow = mobile.evaluate(
            "document.documentElement.scrollWidth - document.documentElement.clientWidth")
        check("mobile 390px: no horizontal overflow", overflow <= 2, overflow)
        mobile.screenshot(path=str(out / "proofs-library-mobile.png"), full_page=False)
        report["screenshots"].append("proofs-library-mobile.png")
        browser.close()

    check("no console errors", not report["consoleErrors"], report["consoleErrors"][:3])
    check("no page errors", not report["pageErrors"], report["pageErrors"][:3])
    check("no failed responses", not report["responseErrors"], report["responseErrors"][:3])

    report["ok"] = not _failures
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n",
                                     encoding="utf-8")
    print(json.dumps({"ok": report["ok"], "checks": len(report["checks"]),
                      "failed": _failures,
                      "consoleErrors": len(report["consoleErrors"]),
                      "pageErrors": len(report["pageErrors"]),
                      "responseErrors": len(report["responseErrors"]),
                      "report": str(out / "report.json")}, ensure_ascii=False, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
