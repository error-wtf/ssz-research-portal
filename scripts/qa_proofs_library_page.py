#!/usr/bin/env python3
"""Static and browser acceptance tests for proofs.html.

Usage: python3 scripts/qa_proofs_library_page.py BASE_URL OUT_DIR

All expected counts come from the versioned atlas JSON files.  The browser
walk collects every result row on every page and compares it with the domain
bundles, so a result cap or broken pager fails even when the first page looks
correct.  Run as user error with Playwright/Chromium available.
"""
from __future__ import annotations

from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
ATLAS = ROOT / "data/proof-atlas"
PAGE_REL = "proofs.html"
DOMAINS = ["rh", "ssz-core", "ssz-m1", "ssz-v26-v27", "ssz-versions", "mathverify", "other"]
NEW_MODULE = "forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean"

report = {
    "base": "", "checks": [], "consoleErrors": [], "pageErrors": [],
    "responseErrors": [], "samplePageErrors": [], "screenshots": [],
    "summary": {}, "ok": False,
}
_failures: list[str] = []


def check(name, ok, detail=""):
    report["checks"].append({"name": name, "ok": bool(ok), "detail": str(detail)[:500]})
    if not ok:
        _failures.append(name)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else f"  → {detail}"))


def wire(page, label):
    page.on("console", lambda msg: report["consoleErrors"].append(f"{label}: {msg.type}: {msg.text}")
            if msg.type == "error" else None)
    page.on("pageerror", lambda err: report["pageErrors"].append(f"{label}: {err}"))
    page.on("response", lambda response: report["responseErrors"].append(
        f"{label}: {response.status} {response.url}") if response.status >= 400 else None)


def wire_sample(page, label):
    page.on("console", lambda msg: report["samplePageErrors"].append(f"{label}: console: {msg.text[:160]}")
            if msg.type == "error" else None)
    page.on("pageerror", lambda err: report["samplePageErrors"].append(f"{label}: pageerror: {str(err)[:160]}"))


def load_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def row_key(item):
    name = item.get("fullName") or item.get("name") or item.get("id") or ""
    source = str(item.get("file") or "") + (f":{item['line']}" if item.get("line") else "")
    return [name, source]


def german(number):
    return f"{number:,}".replace(",", ".")


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report["base"] = base

    manifest = load_json(ATLAS / "manifest.json")
    work_queue = load_json(ATLAS / "work-queue.json")
    curated = load_json(ATLAS / "curation-index.json")
    obligations = load_json(ATLAS / "open-obligations.json")
    modules = load_json(ATLAS / "modules.json")
    coverage = load_json(ATLAS / "source-coverage.json")
    items = []
    for domain in DOMAINS:
        payload = load_json(ATLAS / "domains" / f"{domain}.json")
        for item in payload["items"]:
            item = dict(item)
            item["__domain"] = domain
            items.append(item)
    total = len(items)
    curated_by_id = {item["id"]: item for item in curated["items"]}
    curated_paths = {item.get("detailPage", {}).get("path") for item in curated["items"]}
    expected_keys = [row_key(item) for item in items]
    assert len({tuple(key) for key in expected_keys}) == total, "test keys must be unique"
    report["summary"] = {
        "sourceCommit": manifest["commit"], "declarations": total,
        "leanFiles": modules["count"], "curationRecords": len(curated["items"]),
        "curatedHtmlPages": len(curated_paths),
    }

    # ---------- static and data checks ----------
    page_path = ROOT / PAGE_REL
    check("proofs.html exists", page_path.is_file())
    text = page_path.read_text(encoding="utf-8")
    check("no soft hyphens in proofs.html", "\u00ad" not in text)
    check("no absolute local paths in proofs.html",
          not re.search(r"/[h]ome/|/[t]mp/|/[r]oot/", text))
    check("no cyrillic in proofs.html", not re.search(r"[\u0400-\u04FF]", text))
    check("no CJK in proofs.html", not re.search(r"[\u3000-\u9FFF\uAC00-\uD7AF]", text))
    check("Proofs nav anchor carries aria-current on proofs.html",
          re.search(r'<a href="proofs\.html" aria-current="page">Proofs</a>', text) is not None)
    check("proofs.html reuses proof-atlas-utils.js", "proof-atlas-utils.js" in text)
    check("no MAX_RESULTS cap remains", "MAX_RESULTS" not in text)
    check("pagination slices by computed start/end", "items.slice(start, end)" in text)
    check("public module register is linked", "data/proof-atlas/modules.json" in text)
    check("public source-coverage register is linked", "data/proof-atlas/source-coverage.json" in text)
    check("historical version domain register is linked", "data/proof-atlas/domains/ssz-versions.json" in text)

    root_pages = sorted(ROOT.glob("*.html"))
    check("root pages present", bool(root_pages), len(root_pages))
    bad_nav = [p.name for p in root_pages if not re.search(r'href="proofs\.html"', p.read_text(encoding="utf-8"))]
    check("every root page links to proofs.html", not bad_nav, bad_nav)

    missing_pages = [item.get("detailPage", {}).get("path") for item in curated["items"]
                     if not (ROOT / str(item.get("detailPage", {}).get("path", ""))).is_file()]
    check("all curated detailPage targets exist", not missing_pages, missing_pages)
    check("curation index count matches items", curated.get("count") == len(curated["items"]),
          curated.get("count"))
    check("domain bundles match manifest declarations",
          total == manifest["indexed"]["declarations"] == work_queue["totalDeclarations"],
          (total, manifest["indexed"]["declarations"], work_queue["totalDeclarations"]))
    check("module register matches manifest Lean files",
          modules["count"] == manifest["indexed"]["leanFiles"],
          (modules["count"], manifest["indexed"]["leanFiles"]))
    check("module register covers every declaration file",
          {item["file"] for item in items}.issubset({m["file"] for m in modules["modules"]}))
    check("source coverage is CURRENT", coverage.get("status") == "CURRENT", coverage.get("status"))
    check("source coverage has no missing or changed IDs",
          coverage["declarations"]["addedCount"] == 0
          and coverage["declarations"]["removedCount"] == 0
          and coverage["declarations"]["changedExistingCount"] == 0
          and coverage["modules"]["addedCount"] == 0
          and coverage["modules"]["removedCount"] == 0
          and coverage["modules"]["changedExistingCount"] == 0)
    check("source coverage commit matches manifest", coverage.get("sourceCommit") == manifest["commit"],
          coverage.get("sourceCommit"))
    pre = load_json(ATLAS / "qa/source-coverage-pre-0bf3722/report.json")
    check("pre-sync drift report preserves all 123 formerly missing IDs",
          pre.get("status") == "DRIFT" and pre["declarations"]["addedCount"] == 123
          and len(pre["declarations"]["addedDeclarationIds"]) == 123
          and len(pre["declarations"]["addedTheoremLemmaIds"]) == 89
          and pre["declarations"]["removedCount"] == 0
          and pre["declarations"]["changedExistingCount"] == 0)

    # ---------- browser checks ----------
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"])
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "desktop")
        page.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        try:
            page.wait_for_function(
                "document.querySelectorAll('#pl-results tr').length > 0", timeout=90000)
            loaded = True
        except Exception as exc:  # noqa: BLE001
            check("initial full index renders", False, str(exc)[:300])
            loaded = False
        if not loaded:
            browser.close()
            raise RuntimeError("initial index did not render")

        def normalized(selector):
            return page.locator(selector).inner_text().replace(".", "").replace(" ", "")

        check("stats: indexed declarations match manifest", normalized("#pl-stat-indexed") == str(total),
              page.locator("#pl-stat-indexed").inner_text())
        check("stats: Lean files match manifest",
              normalized("#pl-stat-files") == str(manifest["indexed"]["leanFiles"]),
              page.locator("#pl-stat-files").inner_text())
        check("stats: theorems and lemmas match manifest",
              normalized("#pl-stat-thmlemma") == str(manifest["indexed"]["theoremsAndLemmas"]),
              page.locator("#pl-stat-thmlemma").inner_text())
        check("stats: complete curations match queue",
              normalized("#pl-stat-curated") == f"{work_queue['fullyComplete14of14']}/{work_queue['curationRecords']}",
              page.locator("#pl-stat-curated").inner_text())
        check("stats: public evidence matches fail-closed queue",
              normalized("#pl-stat-public") == str(work_queue["fieldTotals"]["publicly_reachable"]),
              page.locator("#pl-stat-public").inner_text())
        curated_label = page.locator("#pl-stat-curated + .pl-lab").inner_text()
        check("stats: curated label makes no public-verification claim", "öffentlich" not in curated_label.lower(), curated_label)
        curated_lead = page.locator("#pl-curated-lead").inner_text()
        complete_count = work_queue["fullyComplete14of14"]
        public_count = work_queue["fieldTotals"]["publicly_reachable"]
        record_count = work_queue["curationRecords"]
        check("stats: complete and public annotations are separate and current",
              f"{complete_count} von {record_count}" in curated_lead
              and f"{public_count} von {record_count}" in curated_lead
              and "öffentlich per HTTP 200" in curated_lead,
              curated_lead[:500])
        check("stats: commit rendered from manifest", manifest["shortCommit"] in page.locator("#pl-commit").inner_text(),
              page.locator("#pl-commit").inner_text())
        check("stats: RH domain count matches manifest",
              normalized("#pl-dom-rh") == str(manifest["indexed"]["byDomain"]["rh"]["declarations"]),
              page.locator("#pl-dom-rh").inner_text())
        check("stats: open obligations match JSON",
              normalized("#pl-stat-open") == str(len(obligations["items"])),
              page.locator("#pl-stat-open").inner_text())

        nav_proofs = page.locator('.nav-links a[href="proofs.html"]')
        check("nav: Proofs link visible", nav_proofs.count() == 1)
        check("nav: Proofs link marked aria-current", nav_proofs.first.get_attribute("aria-current") == "page")
        curated_cards = page.locator("#pl-curated .pl-card")
        check("curated gallery renders every curation record", curated_cards.count() == len(curated["items"]),
              curated_cards.count())
        page_note = page.locator("#pl-curated-pages")
        check("shared-page count is explicitly rendered", page_note.count() == 1, page_note.count())
        if page_note.count():
            note = page_note.inner_text()
            check("shared-page note distinguishes records and HTML pages",
                  str(len(curated["items"])) in note and str(len(curated_paths)) in note
                  and "geteilt" in note.lower(), note)
        open_items = page.locator("#pl-open-list .pl-ob")
        check("open obligations render every JSON item", open_items.count() == len(obligations["items"]),
              open_items.count())

        module_options = page.locator("#pl-module option")
        check("module register includes every Lean file plus all-option",
              module_options.count() == modules["count"] + 1,
              (module_options.count(), modules["count"] + 1))
        zero_modules = sum(1 for module in modules["modules"] if module.get("declarations") == 0)
        check("module register labels zero-declaration files",
              page.locator("#pl-module option[data-zero-declarations='true']").count() == zero_modules,
              (page.locator("#pl-module option[data-zero-declarations='true']").count(), zero_modules))

        # Collect every row on every page in the exact domain-bundle order.
        page_size = 100
        expected_pages = math.ceil(total / page_size)
        collected = []
        page_counts = []
        for number in range(1, expected_pages + 1):
            info = page.locator("#pl-page-info").inner_text()
            check(f"pager page {number}/{expected_pages}", f"Seite {number} / {expected_pages}" in info, info)
            keys = page.locator("#pl-results tr").evaluate_all(
                """rows => rows.map(row => {
                     const cells = row.querySelectorAll('td');
                     return [cells[0].innerText.trim(), cells[4].innerText.trim()];
                   })""")
            expected = expected_keys[(number - 1) * page_size:number * page_size]
            check(f"page {number} rows match domain bundles exactly", keys == expected,
                  {"rows": len(keys), "expected": len(expected)})
            collected.extend(keys)
            page_counts.append(len(keys))
            if number < expected_pages:
                page.click("#pl-next")
                page.wait_for_function(
                    "n => document.getElementById('pl-page-input').value === String(n)", arg=number + 1)
        check("last-page next button disabled", page.locator("#pl-next").is_disabled())
        check("all result rows collected", len(collected) == total, len(collected))
        check("all result keys unique", len({tuple(key) for key in collected}) == total,
              len({tuple(key) for key in collected}))
        missing = Counter(map(tuple, expected_keys)) - Counter(map(tuple, collected))
        extra = Counter(map(tuple, collected)) - Counter(map(tuple, expected_keys))
        check("no declaration missing from pagination", not missing, list(missing.items())[:5])
        check("no duplicate or unknown declaration in pagination", not extra, list(extra.items())[:5])
        report["summary"]["pagination"] = {
            "pageSize": page_size, "pagesVisited": expected_pages, "rowsCollected": len(collected),
            "pageCounts": page_counts, "missing": sum(missing.values()), "extra": sum(extra.values()),
        }

        # Direct page input returns to the first row.
        page.locator("#pl-page-input").evaluate(
            "el => { el.value='1'; el.dispatchEvent(new Event('change',{bubbles:true})); }")
        page.wait_for_timeout(100)
        first_keys = page.locator("#pl-results tr").evaluate_all(
            """rows => rows.map(row => { const c=row.querySelectorAll('td'); return [c[0].innerText.trim(),c[4].innerText.trim()]; })""")
        check("direct page input returns to first page", first_keys == expected_keys[:page_size])

        # Search waits for the debounced result, then verifies every curated link.
        needle = "a3_eq_closed"
        search_hits = [item for item in items if needle in (
            str(item.get("name") or "") + " " + str(item.get("fullName") or "") + " " + str(item.get("file") or "")
        ).lower()]
        page.fill("#pl-q", needle)
        page.wait_for_function(
            "n => document.querySelectorAll('#pl-results tr').length === n", arg=min(100, len(search_hits)), timeout=15000)
        page.wait_for_timeout(300)
        check("search status reports all hits", german(len(search_hits)) in page.locator("#pl-search-status").inner_text(),
              page.locator("#pl-search-status").inner_text())
        search_rows = page.locator("#pl-results tr").evaluate_all(
            """rows => rows.map(row => { const c=row.querySelectorAll('td');
                 return {key:[c[0].innerText.trim(),c[4].innerText.trim()],
                         links:Array.from(row.querySelectorAll('a')).map(a=>({text:a.innerText.trim(),href:a.getAttribute('href')}))};
               })""")
        check("search rows match independent filter", [row["key"] for row in search_rows] == [row_key(item) for item in search_hits])
        for item in search_hits:
            curation = curated_by_id.get(item["id"])
            if not curation:
                continue
            row = next((row for row in search_rows if row["key"] == row_key(item)), None)
            detail = curation["detailPage"]
            expected_href = detail["path"] + "#" + (detail.get("anchor") or "theorem-detail")
            check(f"curated search link {item['id']}", row is not None and any(
                link["text"] == "Einzelseite" and link["href"] == expected_href for link in row["links"]),
                  expected_href)

        # The newly synchronized module must be visible and completely browsable.
        page.fill("#pl-q", "")
        page.select_option("#pl-module", NEW_MODULE)
        module_hits = [item for item in items if item["file"] == NEW_MODULE]
        page.wait_for_function(
            "n => document.querySelectorAll('#pl-results tr').length === n", arg=len(module_hits), timeout=15000)
        page.wait_for_timeout(300)
        check("new module filter reports every declaration",
              german(len(module_hits)) in page.locator("#pl-search-status").inner_text(),
              page.locator("#pl-search-status").inner_text())
        module_rows = page.locator("#pl-results tr").evaluate_all(
            """rows => rows.map(row => { const c=row.querySelectorAll('td'); return [c[0].innerText.trim(),c[4].innerText.trim()]; })""")
        check("new module rows match source index", module_rows == [row_key(item) for item in module_hits],
              len(module_rows))
        page.select_option("#pl-module", "")

        # Curated-only filter must expose a direct page link for every record.
        page.select_option("#pl-curation", "curated")
        curated_hits = [item for item in items if item["id"] in curated_by_id]
        page.wait_for_function(
            "n => document.querySelectorAll('#pl-results tr').length === n", arg=len(curated_hits), timeout=15000)
        page.wait_for_timeout(300)
        curated_rows = page.locator("#pl-results tr").evaluate_all(
            """rows => rows.map(row => { const c=row.querySelectorAll('td');
                 return {key:[c[0].innerText.trim(),c[4].innerText.trim()],text:row.innerText}; })""")
        check("curated filter rows match curation index",
              [row["key"] for row in curated_rows] == [row_key(item) for item in curated_hits])
        check("every curated filter row has an individual-page link",
              all("Einzelseite" in row["text"] for row in curated_rows))
        page.select_option("#pl-curation", "")

        # Larger page size and last-page boundary.
        page.select_option("#pl-pagesize", "500")
        page.wait_for_function("document.querySelectorAll('#pl-results tr').length === 500", timeout=15000)
        large_pages = math.ceil(total / 500)
        page.click("#pl-last")
        page.wait_for_timeout(150)
        check("500-row pager reaches computed last page",
              f"Seite {large_pages} / {large_pages}" in page.locator("#pl-page-info").inner_text(),
              page.locator("#pl-page-info").inner_text())
        check("500-row last page has exact remainder",
              page.locator("#pl-results tr").count() == total - (large_pages - 1) * 500,
              page.locator("#pl-results tr").count())
        page.select_option("#pl-pagesize", "100")
        page.wait_for_timeout(200)
        page.screenshot(path=str(out / "proofs-library-desktop.png"), full_page=False)
        report["screenshots"].append("proofs-library-desktop.png")

        # Navigation remains present on representative existing pages.
        for sample in ["index.html", "theory.html", "metric.html", "euler-controller.html",
                       "proof-atlas.html", "evidence.html"]:
            sample_page = browser.new_page(viewport={"width": 1440, "height": 900})
            wire_sample(sample_page, sample)
            sample_page.goto(base + "/" + sample, wait_until="domcontentloaded", timeout=60000)
            sample_page.wait_for_timeout(500)
            count = sample_page.locator('a[href="proofs.html"]').count()
            check(f"nav sample {sample}: Proofs link present", count >= 1, count)
            sample_page.close()

        # Mobile regression: long module names must not widen the document.
        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_function("document.querySelectorAll('#pl-results tr').length > 0", timeout=90000)
        overflow = mobile.evaluate("document.documentElement.scrollWidth - document.documentElement.clientWidth")
        check("mobile 390px: no horizontal document overflow", overflow <= 2, overflow)
        table_overflow = mobile.locator("#pl-results-wrap").evaluate("el => el.scrollWidth - el.clientWidth")
        check("mobile table remains internally scrollable", table_overflow >= 0, table_overflow)
        mobile.screenshot(path=str(out / "proofs-library-mobile.png"), full_page=False)
        report["screenshots"].append("proofs-library-mobile.png")
        browser.close()

    check("no console errors", not report["consoleErrors"], report["consoleErrors"][:3])
    check("no page errors", not report["pageErrors"], report["pageErrors"][:3])
    check("no failed responses", not report["responseErrors"], report["responseErrors"][:3])
    report["ok"] = not _failures
    report["checkCount"] = len(report["checks"])
    report["testedAt"] = datetime.now(timezone.utc).isoformat()
    report["testedInputs"] = {
        relative: hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()
        for relative in (
            "proofs.html",
            "data/proof-atlas/manifest.json",
            "data/proof-atlas/work-queue.json",
            "data/proof-atlas/curation-index.json",
            "scripts/qa_proofs_library_page.py",
        )
    }
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"ok": report["ok"], "checks": len(report["checks"]),
                      "failed": _failures, "consoleErrors": len(report["consoleErrors"]),
                      "pageErrors": len(report["pageErrors"]),
                      "responseErrors": len(report["responseErrors"]),
                      "summary": report["summary"], "report": str(out / "report.json")},
                     ensure_ascii=False, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
