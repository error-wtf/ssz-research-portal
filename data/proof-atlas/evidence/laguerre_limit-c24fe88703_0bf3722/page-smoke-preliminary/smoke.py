#!/usr/bin/env python3
"""PRELIMINARY smoke test for the individual laguerre_limit page (not official QA).

Usage: python3 smoke.py BASE_URL OUT_DIR
Loads proofs/xi-phase-laguerre-limit.html from BASE_URL in headless Chromium and
checks structure, lab fields against the frozen 60-dps references, slider/sign/
preset/table interactions, proof player and theme toggle. Role:
PRELIMINARY_SMOKE_NOT_OFFICIAL_QA — the official page QA script (independent
50-dps recomputation, byte-identical repeat, atlas deep link) is a separate
later unit. No fitting; expectations come from the frozen references.
"""
import json
import sys
from pathlib import Path
from playwright.sync_api import sync_playwright

BASE = sys.argv[1].rstrip("/")
OUT = Path(sys.argv[2])
OUT.mkdir(parents=True, exist_ok=True)
out = {"role": "PRELIMINARY_SMOKE_NOT_OFFICIAL_QA", "base": BASE,
       "page": "proofs/xi-phase-laguerre-limit.html", "checks": [],
       "pageErrors": [], "consoleErrors": []}


def check(name, cond, detail=""):
    out["checks"].append({"name": name, "ok": bool(cond), "detail": str(detail)[:300]})


def field(text, name):
    for line in text.splitlines():
        if line.startswith(name):
            return float(line.split("=", 1)[1])
    return None


with sync_playwright() as p:
    browser = p.chromium.launch(executable_path="/usr/bin/chromium", headless=True, args=["--no-sandbox"])
    ctx = browser.new_context(viewport={"width": 1440, "height": 1000})
    page = ctx.new_page()
    page.on("pageerror", lambda e: out["pageErrors"].append(str(e)))
    page.on("console", lambda m: out["consoleErrors"].append(m.text) if m.type == "error" else None)
    resp = page.goto(BASE + "/proofs/xi-phase-laguerre-limit.html", wait_until="networkidle")
    check("HTTP 200", resp.status == 200, resp.status)
    check("title", "laguerre_limit" in page.title(), page.title())
    check("h1 name", "RHPhaseParity.laguerre_limit" in page.locator("h1").inner_text())
    check("badge", "KEIN RH-BEWEIS" in page.locator("#theorem-detail .badge").inner_text())
    check("breadcrumbs", page.locator("nav.breadcrumbs").count() == 1)
    check("main nav links", page.locator(".nav-links a").count() >= 8, page.locator(".nav-links a").count())
    check("elaborated type present", "Filter.Tendsto" in page.locator("#statement-panel pre").first.text_content())
    check("lean source block", "tendsto_slope_zero" in page.locator("#lean-proof").inner_text())
    check("6 proof steps", page.locator(".proof-player .step").count() == 6, page.locator(".proof-player .step").count())
    check("reference rows", page.locator("table tr[id^=ref-row-]").count() == 5, page.locator("table tr[id^=ref-row-]").count())
    check("english section", page.locator("section[lang=en]").count() == 1)

    calc = page.locator("#calc").inner_text()
    for f in ("t=", "u=", "h=", "A(t)=", "A1(t)=", "A2(t)=", "Target=", "P(u,t)=", "Quotient=",
              "Residuum=", "PDerivativeForm=", "PFormResiduum=", "P0Axis=", "ImXAxis=", "ReXpAxis="):
        check(f"calc field {f}", f in calc)
    t0, T0, Q0 = field(calc, "t="), field(calc, "Target="), field(calc, "Quotient=")
    check("initial t=0", t0 == 0.0, t0)
    check("initial u=1e-3", abs(field(calc, "u=") - 1e-3) < 1e-15, field(calc, "u="))
    check("Target matches frozen ref t=0", abs(T0 - 0.01141983083444371834) < 1e-8, T0)
    check("Quotient near Target (u=1e-3)", abs(Q0 - T0) < 1e-6, (Q0, T0))
    check("P0Axis tiny (P_axis illustration)", abs(field(calc, "P0Axis=")) < 1e-9, field(calc, "P0Axis="))
    check("ReXpAxis tiny (X_deriv_axis)", abs(field(calc, "ReXpAxis=")) < 1e-9, field(calc, "ReXpAxis="))
    check("PFormResiduum ~ 0", abs(field(calc, "PFormResiduum=")) < 1e-8, field(calc, "PFormResiduum="))

    page.locator("#logu").fill("-4")
    page.locator("#logu").dispatch_event("input")
    calc2 = page.locator("#calc").inner_text()
    Q1, R1 = field(calc2, "Quotient="), field(calc2, "Residuum=")
    check("u updated to 1e-4", abs(field(calc2, "u=") - 1e-4) < 1e-15, field(calc2, "u="))
    check("residual at 1e-4 roundoff-scale as disclosed (<1e-8)", abs(R1) < 1e-8, R1)
    check("Q(1e-4) matches frozen ref t=0", abs(Q1 - 0.011419830839537092) < 1e-7, Q1)

    page.locator("#logu").fill("-2")
    page.locator("#logu").dispatch_event("input")
    r2 = field(page.locator("#calc").inner_text(), "Residuum=")
    page.locator("#logu").fill("0")
    page.locator("#logu").dispatch_event("input")
    r0 = field(page.locator("#calc").inner_text(), "Residuum=")
    check("residual shrinks u=1 -> u=1e-2 (math dominates)", abs(r2) < abs(r0), (r2, r0))
    page.locator("#logu").fill("-4")
    page.locator("#logu").dispatch_event("input")

    page.locator("#usign").click()
    calc3 = page.locator("#calc").inner_text()
    check("sign toggle flips u", field(calc3, "u=") == -1e-4, field(calc3, "u="))
    check("Q(-u) == Q(u) up to independent roundoff (<1e-8)", abs(field(calc3, "Quotient=") - Q1) < 1e-8,
          (field(calc3, "Quotient="), Q1))

    page.locator('[data-t="1"]').click()
    calc4 = page.locator("#calc").inner_text()
    check("t preset works", field(calc4, "t=") == 1.0, field(calc4, "t="))
    check("Target t=1 matches frozen ref", abs(field(calc4, "Target=") - 0.01095669125098576597) < 1e-8,
          field(calc4, "Target="))

    page.locator("#u-rows button").first.click()
    check("table choose button works", field(page.locator("#calc").inner_text(), "u=") == 1.0)

    page.locator("#next").click()
    page.wait_for_timeout(200)
    check("player advances", "2/6" in page.locator("#step-count").inner_text(), page.locator("#step-count").inner_text())
    check("step 2 active", "tendsto_slope_zero" in page.locator(".proof-player .step.active h3").inner_text())

    theme0 = page.locator("html").get_attribute("data-theme")
    bg0 = page.evaluate("getComputedStyle(document.body).backgroundColor")
    page.locator("[data-theme-toggle]").first.click()
    page.wait_for_timeout(300)
    theme1 = page.locator("html").get_attribute("data-theme")
    bg1 = page.evaluate("getComputedStyle(document.body).backgroundColor")
    check("theme toggles", theme0 != theme1 and bg0 != bg1, (theme0, theme1, bg0, bg1))

    check("no page errors", len(out["pageErrors"]) == 0, out["pageErrors"])
    check("no console errors", len(out["consoleErrors"]) == 0, out["consoleErrors"][:3])
    browser.close()

out["ok"] = all(c["ok"] for c in out["checks"])
out["passed"] = sum(1 for c in out["checks"] if c["ok"])
out["total"] = len(out["checks"])
(OUT / "report.json").write_text(json.dumps(out, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print("SMOKE_OK" if out["ok"] else "SMOKE_FAILED", f"{out['passed']}/{out['total']}")
for c in out["checks"]:
    if not c["ok"]:
        print("FAIL:", c["name"], "|", c["detail"])
