#!/usr/bin/env python3
"""Browser and independent mathematics checks for the individual TotDeriv.a1 page.

Usage: python3 scripts/qa_totderiv_a1_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently with exact rational arithmetic
(fractions.Fraction) for all rational parameter sets; the phi preset uses an
mpmath reference. The browser values come from the page's own JS double
arithmetic, so comparisons use rel=1e-9.
"""

import json
import math
import os
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

from mpmath import mp, mpf
from mpmath import sqrt as mpsqrt
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NAME = "TotDeriv.a1"
MODULE = "E067B2A3Derivative"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"

mp.dps = 50
PHI = (1 + mpsqrt(5)) / 2


def slot_refs(r, p, F, q):
    """Exact rational slot values (a3_eq_closed: a3 == a3closed).

    Anchoring note: these references are an independent re-implementation
    of the Lean definitions (verified against the original source snippets
    and hard literal checks in main()); they are deliberately not imported
    from the page JS. The math reviews additionally re-verified them with
    independent methods (exact polynomial differentiation, sympy over Q)."""
    r, p, F, q = Fr(r), Fr(p), Fr(F), Fr(q)
    a1 = -r * r * q / 2
    a4 = F * q / 2
    a3 = -p * a1 / 2 - r * a4
    a3c = q * (p * r * r / 4 - r * F / 2)
    return {"a1": a1, "a4": a4, "a3": a3, "a3closed": a3c, "residual": a3 - a3c}


def deriv_refs(r0, p0, F0, q0, r1, p1, F1, q1, x0):
    """Exact rational derivative-lab references for the concrete instance
    D = d/dx with linear slot functions (derivative = slope).
    Weg A: product-rule chain on the definition (deriv_a3_prule) with
    D(a1), D(a4) from the helper lemmas. Weg B: closed form
    (deriv_a3closed_explicit). Computed independently."""
    r0, p0, F0, q0 = Fr(r0), Fr(p0), Fr(F0), Fr(q0)
    r1, p1, F1, q1, x0 = Fr(r1), Fr(p1), Fr(F1), Fr(q1), Fr(x0)
    r = r0 + r1 * x0
    p = p0 + p1 * x0
    F = F0 + F1 * x0
    q = q0 + q1 * x0
    Dr, Dp, DF, Dq = r1, p1, F1, q1
    a1 = -r * r * q / 2
    a4 = F * q / 2
    D_a1 = -(2 * r * Dr * q + r * r * Dq) / 2
    D_a4 = (DF * q + F * Dq) / 2
    wegA = -(Dp * a1 + p * D_a1) / 2 - (Dr * a4 + r * D_a4)
    wegB = Dq * (p * r * r / 4 - r * F / 2) + q * (Dp * r * r / 4 + p * r * Dr / 2 - DF * r / 2 - F * Dr / 2)
    return {"r": r, "p": p, "F": F, "q": q, "D_a1": D_a1, "D_a4": D_a4,
            "wegA": wegA, "wegB": wegB, "diff": wegA - wegB}


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"base": base, "checks": [], "consoleErrors": [], "pageErrors": [],
              "responseErrors": [], "screenshots": []}

    def _write_report():
        """Persist the report incrementally so a fail-fast check never
        loses the protocol of all checks executed so far."""
        report["ok"] = (all(item["ok"] for item in report["checks"])
                        and not report["consoleErrors"] and not report["pageErrors"]
                        and not report["responseErrors"])
        (out / "report.json").write_text(
            json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    def check(name, condition, detail=""):
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)})
        if not condition:
            report["failure"] = name
            _write_report()
            raise AssertionError(f"{name}: {detail}")

    def close(actual, wanted, rel=1e-9, absol=1e-12):
        return actual is not None and math.isclose(actual, float(wanted), rel_tol=rel, abs_tol=absol)

    def field(text, key):
        """First number after the first '=' on the line starting with 'key ='."""
        prefix = key + " ="
        for line in text.splitlines():
            if line.startswith(prefix):
                rest = line[len(prefix):]
                match = re.search(NUMBER, rest)
                return float(match.group(0)) if match else None
        return None

    def values(text, keys):
        return {k: field(text, k) for k in keys}

    SLOT_KEYS = ["r", "p", "F", "q", "a1", "a4", "a3", "a3closed", "residual"]
    DERIV_KEYS = ["x0", "r(x0)", "p(x0)", "F(x0)", "q(x0)",
                  "D_a1", "D_a4", "deriv_wegA", "deriv_wegB", "deriv_diff"]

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

    source = (ROOT.parent / "beweise-repo/forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean").read_text(encoding="utf-8")
    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/totderiv_a1.jsonl").read_text(encoding="utf-8").splitlines()
    records = [json.loads(line) for line in kernel_lines if line.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module and kind", record.get("module") == MODULE and record.get("kind") == "def",
          {"module": record.get("module"), "kind": record.get("kind")})
    check("exact elaborated type", record.get("elaboratedType") == "Real → Real → Real",
          record.get("elaboratedType"))
    check("exact type dependencies", record.get("typeDeps") == ["Real"], record.get("typeDeps"))
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
          record.get("axioms"))
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("proof deps contain the compiler literal proof and Real instances",
          "TotDeriv.a1._proof_1" in record.get("proofDeps", []) and "Real" in record.get("proofDeps", []),
          record.get("proofDeps"))

    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"],
        )
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "desktop")
        page.goto(base + "/proofs/totderiv-a1.html", wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(1500)
        check("six individually authored steps", page.locator(".step").count() == 6, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page shows elaborated type", "Real → Real → Real" in body)
        check("page marks abstract identity not P5 numerics proof", "KEIN P5-NUMERIK-NACHWEIS" in body)
        check("page documents the name collision transparently",
              "byte-identisch" in body and "a1-cc72d70ee8" in body)
        check("page states the external P5 numerics are not proven here",
              "extern und hier nicht bewiesen" in body or "nicht bewiesen" in body)
        lean_text = page.locator("#lean-proof").inner_text()
        snippets = [
            "structure TotDeriv where",
            "noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2",
            "noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2",
            "noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q",
            "noncomputable def a3closed (r p F q : ℝ) : ℝ := q * (p * r ^ 2 / 4 - r * F / 2)",
            "theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by",
            "theorem sq (T : TotDeriv) (x : ℝ) : T.D (x ^ 2) = 2 * x * T.D x := by",
            "theorem deriv_a3_prule (T : TotDeriv) (r p F q : ℝ) :",
            "theorem deriv_a3_eq_closed (T : TotDeriv) (r p F q : ℝ) :",
            "theorem deriv_forms_consistent (T : TotDeriv) (r p F q : ℝ) :",
        ]
        for snippet in snippets:
            check("original Lean snippet preserved: " + snippet.split(" (")[0][:44],
                  snippet in source and snippet in lean_text)

        # --- slot explorer defaults: r=2, p=3, F=1, q=4 (exact rational refs) ---
        text = page.locator("#slot-calc").inner_text()
        v = values(text, SLOT_KEYS)
        ref = slot_refs(2, 3, 1, 4)
        check("default r is 2", v["r"] == 2, v["r"])
        check("default p is 3", v["p"] == 3, v["p"])
        check("default F is 1", v["F"] == 1, v["F"])
        check("default q is 4", v["q"] == 4, v["q"])
        for key in ("a1", "a4", "a3", "a3closed"):
            check(f"default {key} matches exact rational reference",
                  close(v[key], ref[key], rel=1e-9), {"browser": v[key], "exact": str(ref[key])})
        check("default a1 equals independent literal -8", close(v["a1"], -8, rel=0, absol=1e-12), v["a1"])
        check("default residual numerically zero (a3_eq_closed)",
              abs(v["residual"]) < 1e-9, v["residual"])
        check("exact reference residual is exactly zero", ref["residual"] == 0, ref["residual"])

        # --- derivative lab defaults: slopes (1,2,-1,3), x0=1 (exact rational refs) ---
        dtext = page.locator("#deriv-calc").inner_text()
        dv = values(dtext, DERIV_KEYS)
        dref = deriv_refs(2, 3, 1, 4, 1, 2, -1, 3, 1)
        check("default x0 is 1", dv["x0"] == 1, dv["x0"])
        for bkey, rkey in (("r(x0)", "r"), ("p(x0)", "p"), ("F(x0)", "F"), ("q(x0)", "q"),
                           ("D_a1", "D_a1"), ("D_a4", "D_a4"),
                           ("deriv_wegA", "wegA"), ("deriv_wegB", "wegB")):
            check(f"default lab {bkey} matches exact rational reference",
                  close(dv[bkey], dref[rkey], rel=1e-9), {"browser": dv[bkey], "exact": str(dref[rkey])})
        check("default wegA equals independent literal 513/4 = 128.25",
              close(dv["deriv_wegA"], Fr(513, 4), rel=0, absol=1e-9), dv["deriv_wegA"])
        check("default deriv_diff numerically zero (deriv_forms_consistent)",
              abs(dv["deriv_diff"]) < 1e-9, dv["deriv_diff"])
        check("exact reference wegA == wegB", dref["wegA"] == dref["wegB"], dref["diff"])

        # --- preset F = 2-phi (repo convention; mpmath reference) ---
        page.locator("#preset-phi").click()
        page.wait_for_timeout(300)
        v = values(page.locator("#slot-calc").inner_text(), SLOT_KEYS)
        Fphi = 2 - PHI
        check("preset F = 2-phi displayed", close(v["F"], float(Fphi), rel=1e-9),
              {"browser": v["F"], "mpmath": float(Fphi)})
        check("preset F matches independent literal 0.3819660112501051",
              close(v["F"], 0.3819660112501051, rel=1e-9), v["F"])
        check("preset phi: residual still numerically zero", abs(v["residual"]) < 1e-9, v["residual"])
        # reference with mpmath for the irrational F
        r_, p_, q_ = mpf(2), mpf(3), mpf(4)
        a1_ = -r_ * r_ * q_ / 2
        a3_ = -p_ * a1_ / 2 - r_ * (Fphi * q_ / 2)
        a3c_ = q_ * (p_ * r_ * r_ / 4 - r_ * Fphi / 2)
        check("preset phi: a3 matches mpmath reference", close(v["a3"], float(a3_), rel=1e-9),
              {"browser": v["a3"], "mpmath": float(a3_)})
        check("preset phi: a3closed matches mpmath reference", close(v["a3closed"], float(a3c_), rel=1e-9),
              {"browser": v["a3closed"], "mpmath": float(a3c_)})

        # --- preset q = 0 (degenerate) ---
        page.locator("#preset-zero").click()
        page.wait_for_timeout(300)
        v = values(page.locator("#slot-calc").inner_text(), SLOT_KEYS)
        check("preset q=0 displayed", v["q"] == 0, v["q"])
        for key in ("a1", "a4", "a3", "a3closed", "residual"):
            check(f"preset q=0: {key} is zero", abs(v[key]) < 1e-12, v[key])

        # --- slider extremes: r=10, p=-10, F=10, q=-10 (exact rational refs) ---
        page.locator("#preset-default").click()
        page.wait_for_timeout(200)
        set_range(page, "#r", 10); set_range(page, "#p", -10)
        set_range(page, "#F", 10); set_range(page, "#q", -10)
        page.wait_for_timeout(300)
        v = values(page.locator("#slot-calc").inner_text(), SLOT_KEYS)
        ref = slot_refs(10, -10, 10, -10)
        for key in ("a1", "a4", "a3", "a3closed"):
            check(f"extreme {key} matches exact rational reference",
                  close(v[key], ref[key], rel=1e-9), {"browser": v[key], "exact": str(ref[key])})
        check("extreme residual small relative to magnitude (a3_eq_closed)",
              abs(v["residual"]) <= 1e-9 * max(1.0, abs(v["a3"])),
              {"residual": v["residual"], "a3": v["a3"]})

        # --- derivative lab extremes: slopes (10,-10,10,-10), x0=-5, intercepts default ---
        page.locator("#preset-default").click()
        page.wait_for_timeout(200)
        set_range(page, "#r1", 10); set_range(page, "#p1", -10)
        set_range(page, "#F1", 10); set_range(page, "#q1", -10)
        set_range(page, "#x0", -5)
        page.wait_for_timeout(300)
        dv = values(page.locator("#deriv-calc").inner_text(), DERIV_KEYS)
        dref = deriv_refs(2, 3, 1, 4, 10, -10, 10, -10, -5)
        for bkey, rkey in (("r(x0)", "r"), ("q(x0)", "q"), ("D_a1", "D_a1"),
                           ("deriv_wegA", "wegA"), ("deriv_wegB", "wegB")):
            check(f"lab extreme {bkey} matches exact rational reference",
                  close(dv[bkey], dref[rkey], rel=1e-9), {"browser": dv[bkey], "exact": str(dref[rkey])})
        check("lab extreme deriv_diff small relative to magnitude (deriv_forms_consistent)",
              abs(dv["deriv_diff"]) <= 1e-9 * max(1.0, abs(dv["deriv_wegA"])),
              {"diff": dv["deriv_diff"], "wegA": dv["deriv_wegA"]})

        # --- proof player ---
        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(1500)
        check("player starts at step one", "Schritt 1/6" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        check("player advances to slot-identity step",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and "a3_eq_closed" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player reaches TotDeriv helper step",
              "Schritt 3/6" in page.locator("#step-count").inner_text()
              and "hadd" in page.locator("#sync-note").inner_text())
        # step-3 preset applied (not manual): slopes (1,0,0,1), x0=0
        dv = values(page.locator("#deriv-calc").inner_text(), DERIV_KEYS)
        dref = deriv_refs(2, 3, 1, 4, 1, 0, 0, 1, 0)
        check("step-3 preset: D_a1 matches exact reference",
              close(dv["D_a1"], dref["D_a1"], rel=1e-9), {"browser": dv["D_a1"], "exact": str(dref["D_a1"])})
        check("step-3 preset: D_a1 equals independent literal -10",
              close(dv["D_a1"], -10, rel=0, absol=1e-9), dv["D_a1"])
        page.locator("#next").click(); page.locator("#next").click(); page.locator("#next").click()
        check("player reaches consistency step",
              "Schritt 6/6" in page.locator("#step-count").inner_text()
              and "deriv_forms_consistent" in page.locator("#sync-note").inner_text())
        dv = values(page.locator("#deriv-calc").inner_text(), DERIV_KEYS)
        dref = deriv_refs(2, 3, 1, 4, 1, 2, -1, 3, 1)
        check("step-6 preset: wegA matches exact reference 513/4",
              close(dv["deriv_wegA"], dref["wegA"], rel=1e-9), {"browser": dv["deriv_wegA"], "exact": str(dref["wegA"])})
        check("step-6 preset: deriv_diff numerically zero", abs(dv["deriv_diff"]) < 1e-9, dv["deriv_diff"])
        page.locator("#prev").click()
        check("player moves backwards", "Schritt 5/6" in page.locator("#step-count").inner_text())
        set_range(page, "#r", 7)
        page.locator("#next").click()
        check("manual parameter is not overwritten",
              close(values(page.locator("#slot-calc").inner_text(), SLOT_KEYS)["r"], 7, rel=0, absol=1e-12),
              page.locator("#slot-calc").inner_text())
        page.locator("#reset").click()
        check("player reset works", "Schritt 1/6" in page.locator("#step-count").inner_text())
        # reset hands parameter control back to the player: next applies the step preset
        page.locator("#next").click()
        pv = values(page.locator("#slot-calc").inner_text(), SLOT_KEYS)
        check("player preset values applied after reset (step 2: r=2, p=3, F=1, q=4)",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and pv["r"] == 2 and pv["p"] == 3 and pv["F"] == 1 and pv["q"] == 4,
              {"step": page.locator("#step-count").inner_text(), "r": pv["r"], "q": pv["q"]})

        page.locator("#preset-default").click()
        page.wait_for_timeout(300)
        page.locator("#explorer-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "totderiv-a1-slots-desktop.png"), full_page=False)
        report["screenshots"].append("totderiv-a1-slots-desktop.png")
        page.locator("#deriv-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "totderiv-a1-deriv-desktop.png"), full_page=False)
        report["screenshots"].append("totderiv-a1-deriv-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/proofs/totderiv-a1.html", wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#preset-zero").click()
        mobile.wait_for_timeout(300)
        mvals = values(mobile.locator("#slot-calc").inner_text(), SLOT_KEYS)
        check("mobile preset updates mathematics",
              abs(mvals["a1"]) < 1e-12 and mvals["q"] == 0,
              {"browser": mvals["a1"], "q": mvals["q"]})
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "totderiv-a1-mobile.png"), full_page=False)
        report["screenshots"].append("totderiv-a1-mobile.png")
        browser.close()

    _write_report()
    print(json.dumps({"ok": report["ok"], "checks": len(report["checks"]),
                      "consoleErrors": report["consoleErrors"], "pageErrors": report["pageErrors"],
                      "responseErrors": report["responseErrors"], "report": str(out / "report.json")}, indent=2))
    if not report["ok"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
