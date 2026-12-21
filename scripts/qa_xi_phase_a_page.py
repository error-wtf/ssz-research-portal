#!/usr/bin/env python3
"""Browser and independent mathematics checks for the individual RHPhaseParity.A page.

Usage: python3 scripts/qa_xi_phase_a_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently with mpmath at 50 decimal digits;
the browser values come from the page's own JS arithmetic.
"""

import json
import math
import os
import re
import sys
from pathlib import Path

from mpmath import diff, gamma, mp, mpc, mpf, pi, zeta
from mpmath import re as mp_re
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NAME = "RHPhaseParity.A"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"

mp.dps = 50


def xi_mp(s):
    return s * (s - 1) / 2 * pi ** (-s / 2) * gamma(s / 2) * zeta(s)


def A_mp(t):
    return mp_re(xi_mp(mpf(1) / 2 + mpc(0, 1) * mpf(t)))


def refs(t):
    """Independent 50-digit reference values for A, A', A'' and L at t."""
    a = A_mp(t)
    ap = diff(A_mp, mpf(t))
    app = diff(A_mp, mpf(t), 2)
    return {
        "A": float(a),
        "Ap": float(ap),
        "App": float(app),
        "L": float(ap * ap - a * app),
        "Im": float(abs(xi_mp(mpf(1) / 2 + mpc(0, 1) * mpf(t)).imag)),
    }


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"base": base, "checks": [], "consoleErrors": [], "pageErrors": [],
              "responseErrors": [], "screenshots": []}

    def check(name, condition, detail=""):
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)})
        if not condition:
            raise AssertionError(f"{name}: {detail}")

    def close(actual, wanted, rel=1e-9, absol=1e-12):
        return actual is not None and math.isclose(actual, wanted, rel_tol=rel, abs_tol=absol)

    def field(text, key):
        """Extract the first number after the first '=' on the matching line."""
        for line in text.splitlines():
            if key(line):
                rest = line.split("=", 1)[1]
                match = re.search(NUMBER, rest)
                return float(match.group(0)) if match else None
        return None

    def calc_values(text):
        return {
            "t": field(text, lambda l: l.startswith("t=")),
            "A": field(text, lambda l: l.startswith("A(t)=")),
            "Im": field(text, lambda l: l.startswith("Im ")),
            "ReXp": field(text, lambda l: l.startswith("Re X")),
            "dA": field(text, lambda l: "Zentraldifferenz=" in l),
            "minusImXp": field(text, lambda l: "reelle Richtung=" in l),
            "d2A": field(text, lambda l: "\u2033" in l),
            "L": field(text, lambda l: l.startswith("L(t)=")),
        }

    def set_range(page, selector, value):
        page.locator(selector).evaluate(
            "(el,value)=>{el.value=String(value);el.dispatchEvent(new Event('input',{bubbles:true}));}", value
        )

    def wire(page, label):
        page.on("console", lambda msg: report["consoleErrors"].append(
            {"page": label, "type": msg.type, "text": msg.text}) if msg.type == "error" else None)
        page.on("pageerror", lambda error: report["pageErrors"].append({"page": label, "text": str(error)}))
        page.on("response", lambda response: report["responseErrors"].append(
            {"page": label, "status": response.status, "url": response.url}) if response.status >= 400 else None)

    source = (ROOT.parent / "beweise-repo/forschung/riemann/xi/XiPhase.lean").read_text(encoding="utf-8")
    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/xi_phase_a.jsonl").read_text(encoding="utf-8").splitlines()
    records = [json.loads(line) for line in kernel_lines if line.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module and kind", record.get("module") == "XiPhase" and record.get("kind") == "def",
          { "module": record.get("module"), "kind": record.get("kind")})
    check("exact elaborated type", record.get("elaboratedType") == "Real → Real", record.get("elaboratedType"))
    check("exact type dependencies", record.get("typeDeps") == ["Real"], record.get("typeDeps"))
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
          record.get("axioms"))
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("proof deps contain X and Complex.re",
          "RHPhaseParity.X" in record.get("proofDeps", []) and "Complex.re" in record.get("proofDeps", []),
          record.get("proofDeps"))

    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"],
        )
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "desktop")
        page.goto(base + "/proofs/xi-phase-a.html", wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(2500)
        check("six individually authored steps", page.locator(".step").count() == 6, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page shows elaborated type", "Real → Real" in body)
        check("page marks definition not RH proof", "KEIN RH-BEWEIS" in body)
        check("page states open sign hypothesis", "sign hypothesis remains open" in body or
              "Vorzeichenbedingung ist im Modul ausdrücklich als offen" in body)
        lean_text = page.locator("#lean-proof").inner_text()
        snippets = [
            "def A (t : ℝ) : ℝ := (X (t*I)).re",
            "theorem A_real (t : ℝ) : (A t : ℂ) = X (t*I) := by",
            "theorem X_deriv_axis (t : ℝ) : (deriv X (t*I)).re = 0 := by",
            "theorem A_derivative (t : ℝ) : HasDerivAt A (-(deriv X (t*I)).im) t := by",
            "theorem A_second (t : ℝ) : HasDerivAt (deriv A) (-(deriv (deriv X) (t*I)).re) t := by",
            "theorem laguerre_boundary (t : ℝ) :",
            "theorem laguerre_limit (t : ℝ) :",
        ]
        for snippet in snippets:
            check("original Lean snippet preserved: " + snippet.split(" (")[0][:40],
                  snippet in source and snippet in lean_text)

        # --- default t = 0 ---
        text = page.locator("#calc").inner_text()
        values = calc_values(text)
        ref = refs(0)
        check("default t is 0", values["t"] == 0, values["t"])
        check("A(0) matches 50-digit mpmath reference", close(values["A"], ref["A"], rel=1e-12),
              {"browser": values["A"], "mpmath": ref["A"]})
        check("A(0) matches independent literal", close(values["A"], 0.497120778188314, rel=1e-12), values["A"])
        check("Im xi(1/2) numerically zero (A_real consistency)", abs(values["Im"]) < 1e-12, values["Im"])
        check("Re X'(0) numerically zero (X_deriv_axis consistency)", abs(values["ReXp"]) < 1e-9, values["ReXp"])
        check("A'(0) numerically zero (evenness consistency)", abs(values["dA"]) < 1e-9, values["dA"])
        check("A''(0) matches mpmath reference", close(values["d2A"], ref["App"], rel=1e-6, absol=1e-9),
              {"browser": values["d2A"], "mpmath": ref["App"]})
        check("L(0) matches mpmath reference", close(values["L"], ref["L"], rel=1e-6, absol=1e-12),
              {"browser": values["L"], "mpmath": ref["L"]})

        # --- preset t = 5 ---
        page.locator("#preset-five").click()
        page.wait_for_timeout(300)
        text = page.locator("#calc").inner_text()
        values = calc_values(text)
        ref = refs(5)
        check("preset t=5 displayed", close(values["t"], 5, rel=0, absol=1e-12), values["t"])
        check("A(5) matches mpmath reference", close(values["A"], ref["A"], rel=1e-12),
              {"browser": values["A"], "mpmath": ref["A"]})
        check("A(5) matches independent literal", close(values["A"], 0.275549997344204, rel=1e-12), values["A"])
        check("A'(5) central difference matches mpmath", close(values["dA"], ref["Ap"], rel=1e-6, absol=1e-9),
              {"browser": values["dA"], "mpmath": ref["Ap"]})
        check("-Im X'(5) real-direction matches mpmath A'(5)",
              close(values["minusImXp"], ref["Ap"], rel=1e-6, absol=1e-9),
              {"browser": values["minusImXp"], "mpmath": ref["Ap"]})
        check("A_derivative cross-check: both browser computations agree",
              math.isclose(values["dA"], values["minusImXp"], rel_tol=1e-6, abs_tol=1e-9),
              {"dA": values["dA"], "minusImXp": values["minusImXp"]})
        check("A''(5) matches mpmath reference", close(values["d2A"], ref["App"], rel=1e-5, absol=1e-9),
              {"browser": values["d2A"], "mpmath": ref["App"]})
        check("L(5) matches mpmath reference", close(values["L"], ref["L"], rel=1e-5, absol=1e-12),
              {"browser": values["L"], "mpmath": ref["L"]})
        check("Im xi(1/2+5i) numerically zero", abs(values["Im"]) < 1e-12, values["Im"])
        check("Re X'(5i) numerically zero", abs(values["ReXp"]) < 1e-9, values["ReXp"])

        # --- preset first zero ordinate ---
        page.locator("#preset-zero1").click()
        page.wait_for_timeout(300)
        text = page.locator("#calc").inner_text()
        values = calc_values(text)
        t1 = 14.134725141734695
        ref = refs(t1)
        check("preset displays exact first ordinate", close(values["t"], t1, rel=0, absol=1e-9), values["t"])
        check("A vanishes at first ordinate (browser)", abs(values["A"]) < 1e-12, values["A"])
        check("A vanishes at first ordinate (mpmath)", abs(ref["A"]) < 1e-12, ref["A"])
        check("A'(t1) matches mpmath reference", close(values["dA"], ref["Ap"], rel=1e-5, absol=1e-9),
              {"browser": values["dA"], "mpmath": ref["Ap"]})
        check("L(t1) matches mpmath reference", close(values["L"], ref["L"], rel=1e-4, absol=1e-12),
              {"browser": values["L"], "mpmath": ref["L"]})

        # --- preset second zero ordinate ---
        page.locator("#preset-zero2").click()
        page.wait_for_timeout(300)
        values = calc_values(page.locator("#calc").inner_text())
        t2 = 21.022039638771552
        check("preset displays exact second ordinate", close(values["t"], t2, rel=0, absol=1e-9), values["t"])
        check("A vanishes at second ordinate (browser)", abs(values["A"]) < 1e-12, values["A"])
        check("A vanishes at second ordinate (mpmath)", abs(refs(t2)["A"]) < 1e-12, refs(t2)["A"])

        # --- evenness consistency (immediate consequence of X_neg) ---
        set_range(page, "#t", -5)
        page.wait_for_timeout(300)
        minus = calc_values(page.locator("#calc").inner_text())
        set_range(page, "#t", 5)
        page.wait_for_timeout(300)
        plus = calc_values(page.locator("#calc").inner_text())
        check("A(-5) equals A(5) numerically (X_neg consistency)",
              math.isclose(minus["A"], plus["A"], rel_tol=1e-12, abs_tol=1e-15),
              {"A(-5)": minus["A"], "A(5)": plus["A"]})

        # --- marker moves with the slider ---
        old_cx = page.locator("#a-point").get_attribute("cx")
        set_range(page, "#t", 10)
        page.wait_for_timeout(300)
        check("marker moves with parameter", page.locator("#a-point").get_attribute("cx") != old_cx,
              {"old": old_cx, "new": page.locator("#a-point").get_attribute("cx")})
        values = calc_values(page.locator("#calc").inner_text())
        ref = refs(10)
        check("A(10) matches mpmath reference", close(values["A"], ref["A"], rel=1e-12),
              {"browser": values["A"], "mpmath": ref["A"]})
        check("A(10) matches independent literal", close(values["A"], 0.0379678503109357, rel=1e-11), values["A"])

        # --- proof player ---
        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(2500)
        check("player starts at step one", "Schritt 1/6" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        check("player advances to A_real step",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and "A_real" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player reaches X_deriv_axis step",
              "Schritt 3/6" in page.locator("#step-count").inner_text()
              and "X_deriv_axis" in page.locator("#sync-note").inner_text())
        page.locator("#next").click(); page.locator("#next").click(); page.locator("#next").click()
        check("player reaches laguerre step",
              "Schritt 6/6" in page.locator("#step-count").inner_text()
              and "laguerre" in page.locator("#sync-note").inner_text().lower())
        page.locator("#prev").click()
        check("player moves backwards", "Schritt 5/6" in page.locator("#step-count").inner_text())
        set_range(page, "#t", 7.5)
        page.locator("#next").click()
        check("manual parameter is not overwritten",
              close(calc_values(page.locator("#calc").inner_text())["t"], 7.5, rel=0, absol=1e-9),
              page.locator("#calc").inner_text())
        page.locator("#reset").click()
        check("player reset works", "Schritt 1/6" in page.locator("#step-count").inner_text())

        set_range(page, "#t", 5)
        page.wait_for_timeout(300)
        page.locator("#explorer-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "xi-phase-a-explorer-desktop.png"), full_page=False)
        report["screenshots"].append("xi-phase-a-explorer-desktop.png")
        page.locator("#laguerre-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "xi-phase-a-laguerre-desktop.png"), full_page=False)
        report["screenshots"].append("xi-phase-a-laguerre-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/proofs/xi-phase-a.html", wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(2500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#preset-zero1").click()
        mobile.wait_for_timeout(300)
        mvalues = calc_values(mobile.locator("#calc").inner_text())
        check("mobile preset updates mathematics", abs(mvalues["A"]) < 1e-12, mvalues["A"])
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "xi-phase-a-mobile.png"), full_page=False)
        report["screenshots"].append("xi-phase-a-mobile.png")
        browser.close()

    report["ok"] = (all(item["ok"] for item in report["checks"])
                    and not report["consoleErrors"] and not report["pageErrors"] and not report["responseErrors"])
    (out / "report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({"ok": report["ok"], "checks": len(report["checks"]),
                      "consoleErrors": report["consoleErrors"], "pageErrors": report["pageErrors"],
                      "responseErrors": report["responseErrors"], "report": str(out / "report.json")}, indent=2))
    if not report["ok"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()