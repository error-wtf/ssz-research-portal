#!/usr/bin/env python3
"""Proofs -> Atlas -> individual RH.ChebyshevRamp.A_ramp deep-link QA."""
import json
import os
from pathlib import Path
import re
import sys
from urllib.parse import urlsplit
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
UNIT = "a_ramp-6b7a7389f5"
NAME = "RH.ChebyshevRamp.A_ramp"
PAGE_REL = "proofs/chebyshev-ramp-a-ramp.html"


def main():
    if len(sys.argv) != 3:
        print("usage: qa_chebyshev_ramp_a_ramp_atlas.py BASE_URL OUT_DIR", file=sys.stderr)
        return 2
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"unit": UNIT, "mode": "atlas-deep-link", "base": base, "checks": [],
              "consoleErrors": [], "pageErrors": [], "responseErrors": [], "screenshots": [], "ok": False}

    def check(name, condition, detail=""):
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)[:800]})

    with sync_playwright() as p:
        browser = p.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"), headless=True, args=["--no-sandbox"])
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
        check("atlas deep link resolves exact declaration", fragment == f"#id={UNIT}" and "A_ramp" in body, {"fragment": fragment, "namePresent": "A_ramp" in body})
        individual = atlas.locator(f'a[href*="{PAGE_REL}"]')
        check("atlas deep link has individual page link", individual.count() >= 1, individual.count())
        atlas.screenshot(path=str(out / "atlas.png"), full_page=True)
        report["screenshots"].append("atlas.png")

        link = individual.first
        if link.get_attribute("target") == "_blank":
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
        heading = landed.locator("#theorem-detail h1 code").inner_text()
        check("deep link lands on exact individual declaration", urlsplit(landed.url).path.endswith("/" + PAGE_REL) and heading == NAME, {"url": landed.url, "heading": heading})
        landed.locator("#next").click()
        landed.wait_for_timeout(200)
        check("deep link individual player advances", "step-panel-1" in (landed.locator(".step.active").get_attribute("id") or "") and "2/6" in landed.locator("#step-count").inner_text(), landed.locator("#step-count").inner_text())

        # Fixed preset X=3: exact A_ramp(3) = log(2)/6 ≈ 0.11552453009332421.
        landed.locator('.controls button[data-x="3"]').click()
        landed.wait_for_timeout(300)
        calc = landed.locator("#calc").inner_text()

        def field(label):
            match = re.search(r"^" + re.escape(label) + r"=([^\n]+)", calc, re.MULTILINE)
            return float(match.group(1)) if match else None

        x_val = field("X")
        a_val = field("A_ramp(X)")
        int_val = field("IntegralPsi")
        res_val = field("IntegralResiduum")
        expected_a3 = 0.11552453009332421
        math_ok = (
            x_val is not None and abs(x_val - 3.0) < 1e-12
            and a_val is not None and abs(a_val - expected_a3) < 1e-10
            and int_val is not None and abs(int_val - expected_a3) < 1e-10
            and res_val is not None and abs(res_val) < 1e-12
        )
        check("deep link mathematical interaction works", math_ok,
              {"X": x_val, "A_ramp": a_val, "integral": int_val, "residual": res_val})
        landed.screenshot(path=str(out / "landed.png"), full_page=True)
        report["screenshots"].append("landed.png")
        check("no console errors", not report["consoleErrors"], report["consoleErrors"])
        check("no page errors", not report["pageErrors"], report["pageErrors"])
        check("no response errors", not report["responseErrors"], report["responseErrors"])
        browser.close()

    report["passed"] = sum(1 for row in report["checks"] if row["ok"])
    report["total"] = len(report["checks"])
    report["ok"] = all(row["ok"] for row in report["checks"]) and not report["pageErrors"]
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"ATLAS QA {'OK' if report['ok'] else 'FAILED'} {report['passed']}/{report['total']} report={out / 'report.json'}")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
