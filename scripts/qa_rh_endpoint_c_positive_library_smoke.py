#!/usr/bin/env python3
"""Targeted Proofs-library and Proof-Atlas smoke for endpoint_C_positive.

Usage: python3 scripts/qa_rh_endpoint_c_positive_library_smoke.py BASE_URL OUT_DIR [EXPECTED_PORTAL_COMMIT]
"""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
import urllib.request

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
UNIT = "endpoint_c_positive-1552b4abf4"
PAGE_REL = "proofs/rh-endpoint-c-positive.html"


def fetch_json(base: str, rel: str):
    with urllib.request.urlopen(f"{base}/{rel}", timeout=45) as response:
        return json.loads(response.read())


def main() -> int:
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    expected_commit = sys.argv[3] if len(sys.argv) > 3 else None
    out.mkdir(parents=True, exist_ok=True)
    work = fetch_json(base, "data/proof-atlas/work-queue.json")
    curated = fetch_json(base, "data/proof-atlas/curation-index.json")
    deployment = fetch_json(base, "data/proof-atlas/deployment.json")
    report = {"unit": UNIT, "base": base, "deployment": deployment,
              "expectedPortalCommit": expected_commit,
              "checkedAt": datetime.now(timezone.utc).isoformat(), "checks": [],
              "consoleErrors": [], "pageErrors": [], "responseErrors": [], "ok": False}

    def check(name, condition, detail=""):
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)[:500]})
        print(("PASS " if condition else "FAIL ") + name + ("" if condition else f" → {detail}"))

    def wire(page, label):
        page.on("console", lambda m: report["consoleErrors"].append(f"{label}: {m.text}") if m.type == "error" else None)
        page.on("pageerror", lambda e: report["pageErrors"].append(f"{label}: {e}"))
        page.on("response", lambda r: report["responseErrors"].append(f"{label}: {r.status} {r.url}") if r.status >= 400 else None)

    complete = work["fullyComplete14of14"]
    records = curated["count"]
    check("served curation count consistent", records == len(curated["items"]), records)
    check("expected new complete count", complete == 41, complete)
    check("expected new curation record count", records == 41, records)
    check("deployment commit matches expected", expected_commit is None or deployment.get("portalCommit") == expected_commit,
          deployment.get("portalCommit"))

    with sync_playwright() as p:
        browser = p.chromium.launch(executable_path="/usr/bin/chromium", headless=True, args=["--no-sandbox"])
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "library")
        page.goto(base + "/proofs.html", wait_until="domcontentloaded", timeout=60000)
        page.wait_for_function("document.querySelectorAll('#pl-results tr').length > 0", timeout=90000)
        norm = lambda selector: page.locator(selector).inner_text().replace(".", "").replace(" ", "")
        check("library indexed declarations 6909", norm("#pl-stat-indexed") == "6909", page.locator("#pl-stat-indexed").inner_text())
        check("library Lean files 766", norm("#pl-stat-files") == "766", page.locator("#pl-stat-files").inner_text())
        check("library complete/curation stats", norm("#pl-stat-curated") == f"{complete}/{records}",
              page.locator("#pl-stat-curated").inner_text())
        check("library gallery renders every record", page.locator("#pl-curated .pl-card").count() == records,
              page.locator("#pl-curated .pl-card").count())
        page.select_option("#pl-curation", "curated")
        page.wait_for_function("n => document.querySelectorAll('#pl-results tr').length === n", arg=records, timeout=30000)
        check("curated filter shows every record", page.locator("#pl-results tr").count() == records)
        rows = page.locator("#pl-results tr").evaluate_all("""rows => rows.map(row => ({
            text: row.innerText,
            links: Array.from(row.querySelectorAll('a')).map(a => ({text:a.innerText.trim(),href:a.getAttribute('href')}))
        }))""")
        matches = [row for row in rows if "endpoint_C_positive" in row["text"]]
        check("endpoint rows present including byte-identical copies", len(matches) >= 1, len(matches))
        target = [row for row in matches if "eigen/riemann/lean-bridge/EndpointBounds.lean" in row["text"]]
        check("exact lean-bridge row unique", len(target) == 1, len(target))
        assert len(target) == 1
        links = [link for link in target[0]["links"] if link["text"] == "Einzelseite"]
        check("exact individual link present", len(links) == 1, links)
        expected_href = PAGE_REL + "#theorem-detail"
        check("individual link path and fragment", len(links) == 1 and links[0]["href"] == expected_href, links)
        other_curated = [link for row in matches for link in row["links"]
                         if link["text"] == "Einzelseite" and "rh-endpoint-c-positive" in str(link["href"])]
        check("duplicate IDs do not inherit the new curation", len(other_curated) == 1, other_curated)
        page.locator("#pl-results tr").filter(has_text="eigen/riemann/lean-bridge/EndpointBounds.lean").locator("a", has_text="Einzelseite").click()
        page.wait_for_load_state("domcontentloaded")
        check("library navigation to individual page", page.url == f"{base}/{PAGE_REL}#theorem-detail", page.url)
        check("individual heading after library navigation", page.locator("#theorem-detail h1 code").inner_text() == "endpoint_C_positive")
        page.click('[data-preset="gap"]')
        check("library-to-page gap interaction", page.inner_text("#c-value") == "C = 2002001"
              and "T₁=1000000, B=1001, T₂=1002001, C=2002001" in page.inner_text("#calc"))
        page.click("#next")
        check("library-to-page player interaction", page.inner_text("#step-count") == "Schritt 2/5")

        atlas = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(atlas, "atlas")
        atlas.goto(base + "/proof-atlas.html#id=" + UNIT, wait_until="domcontentloaded", timeout=60000)
        atlas.wait_for_function("document.getElementById('det-title').textContent === 'endpoint_C_positive'", timeout=90000)
        check("atlas deep link selects exact declaration", atlas.locator("#det-title").inner_text() == "endpoint_C_positive")
        check("atlas exact source file", "eigen/riemann/lean-bridge/EndpointBounds.lean:18" in atlas.locator("#det-file").inner_text(),
              atlas.locator("#det-file").inner_text())
        atlas.wait_for_function("document.querySelector('#det-curated a') !== null", timeout=90000)
        href = atlas.locator("#det-curated a").get_attribute("href")
        check("atlas curated link path and fragment", href == expected_href, href)
        check("atlas kernel export and dependency counts", "Kernel-Export" in atlas.locator("#det-kstatus").inner_text()
              and "32" in atlas.locator("#det-kcounts").inner_text()
              and "233" in atlas.locator("#det-kcounts").inner_text(),
              atlas.locator("#det-kcounts").inner_text())
        atlas.locator("#det-curated a").click()
        atlas.wait_for_load_state("domcontentloaded")
        check("atlas navigation to individual page", atlas.url == f"{base}/{PAGE_REL}#theorem-detail", atlas.url)
        atlas.click('[data-preset="basic"]')
        check("atlas-to-page basic interaction", atlas.inner_text("#c-value") == "C = 13"
              and "T₁=4, B=3, T₂=9, C=13" in atlas.inner_text("#calc"))
        atlas.click('[data-preset="p0zero"]')
        check("atlas-to-page totalization interaction", "mathematisch definiert (d≠0 und p₀≠0): false" in atlas.inner_text("#calc")
              and "exakt (Lean-totalisiert): T₁=1, B=3, T₂=0, C=1" in atlas.inner_text("#calc"))

        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.click('[data-preset="gap"]')
        check("mobile gap interaction", mobile.inner_text("#c-value") == "C = 2002001")
        overflow = mobile.evaluate("document.documentElement.scrollWidth - document.documentElement.clientWidth")
        check("mobile no horizontal overflow", overflow <= 1, overflow)
        mobile.click("#next")
        check("mobile player interaction", mobile.inner_text("#step-count") == "Schritt 2/5")
        mobile.screenshot(path=str(out / "mobile.png"), full_page=True)
        browser.close()

    check("no console errors", not report["consoleErrors"], report["consoleErrors"][:3])
    check("no page errors", not report["pageErrors"], report["pageErrors"][:3])
    check("no response errors", not report["responseErrors"], report["responseErrors"][:3])
    report["ok"] = all(c["ok"] for c in report["checks"])
    report["passed"] = sum(1 for c in report["checks"] if c["ok"])
    report["total"] = len(report["checks"])
    path = out / "report.json"
    path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print("LIBRARY_TARGET_SMOKE", report["passed"], "/", report["total"], "OK", report["ok"])
    print("SHA256", hashlib.sha256(path.read_bytes()).hexdigest())
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
