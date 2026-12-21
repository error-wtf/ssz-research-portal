#!/usr/bin/env python3
"""Browser and independent mathematics checks for the E067B2A3Radial.a1 page.

Usage: python3 scripts/qa_e067b2a3radial_a1_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently with exact rational arithmetic
(fractions.Fraction). The page profiles are chosen so that f(r)*h(r) is a
perfect square on the non-negative domain (f=(r+a)^2, h=(r+c)^2, hence
q=(r+a)(r+c) exactly), making every reference value an exact rational.
Anchoring note: these references are an independent re-implementation of
the Lean definitions and theorem formulas (verified against the original
source snippets and hard literal checks in main()); they are deliberately
not imported from the page JS.
"""

import json
import math
import os
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NAME = "E067B2A3Radial.a1"
MODULE = "E067B2A3Radial"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"


def refs(a, c, e, g, r, mode):
    """Exact rational references for the page profiles.

    f=(r+a)^2, h=(r+c)^2, q=sqrt(f*h)=(r+a)(r+c) exactly on the domain,
    phi=r^2+e*r, F=2-phi, p=g*r (frei) or p=phi'=2r+e with phi''=2 (profil).
    formel: the module's theorem formula (hasDerivAt_a3_expanded /
    hasDerivAt_a3_profile, closed-form route). direkt: independent direct
    product-rule chain on the definition (cross-check, not a formal theorem).
    Returns None for derivative quantities when the hypothesis 0 < f*h is
    violated."""
    a, c, e, g, r = Fr(a), Fr(c), Fr(e), Fr(g), Fr(r)
    f = (r + a) ** 2
    df = 2 * (r + a)
    h = (r + c) ** 2
    dh = 2 * (r + c)
    fh = f * h
    hyp = fh > 0
    q = (r + a) * (r + c)
    assert q * q == fh
    phi = r * r + e * r
    dphi = 2 * r + e
    F = 2 - phi
    DF = -dphi
    if mode == "profil":
        p = 2 * r + e
        dp = Fr(2)
        d2 = Fr(2)
    else:
        p = g * r
        dp = g
        d2 = None
    a1 = -(r * r) * q / 2
    a4 = F * q / 2
    a3 = -p * a1 / 2 - r * a4
    a3c = q * (p * r * r / 4 - r * F / 2)
    out = {"f": f, "h": h, "q": q, "phi": phi, "dphi": dphi, "F": F,
           "p": p, "dp": dp, "a1": a1, "a4": a4, "a3": a3, "a3c": a3c,
           "resid": a3 - a3c, "hyp": hyp}
    if hyp:
        Dq = (df * h + f * dh) / (2 * q)
        assert Dq == 2 * r + a + c  # independent closed form on the domain
        if mode == "profil":
            formel = Dq * (dphi * r * r / 4 - r * F / 2) + q * (d2 * r * r / 4 + dphi * r / 2 - F / 2 + r * dphi / 2)
        else:
            formel = Dq * (p * r * r / 4 - r * F / 2) + q * (dp * r * r / 4 + p * r / 2 - F / 2 + r * dphi / 2)
        D_a1 = -(2 * r * q + r * r * Dq) / 2
        D_a4 = (DF * q + F * Dq) / 2
        direkt = -(dp * a1 + p * D_a1) / 2 - (a4 + r * D_a4)
        out.update({"Dq": Dq, "formel": formel, "D_a1": D_a1, "D_a4": D_a4,
                    "direkt": direkt, "diff": formel - direkt})
    else:
        out.update({"Dq": None, "formel": None, "D_a1": None, "D_a4": None,
                    "direkt": None, "diff": None})
    return out


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"base": base, "checks": [], "consoleErrors": [], "pageErrors": [],
              "responseErrors": [], "screenshots": []}
    main.report = report  # fuer den __main__-Wrapper bei unerwarteten Exceptions
    main.out = out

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
        """First whitespace-delimited token after the first '=' on the line
        starting with 'key =', parsed as a number; non-numeric tokens (n/a,
        true, mode names) yield None. Parsing only the first token avoids
        picking up digits from the trailing explanation text."""
        prefix = key + " ="
        for line in text.splitlines():
            if line.startswith(prefix):
                rest = line[len(prefix):].strip()
                tokens = rest.split()
                token = tokens[0] if tokens else ""
                return float(token) if re.fullmatch(NUMBER, token) else None
        return None

    def values(text, keys):
        return {k: field(text, k) for k in keys}

    def has_line(text, key):
        """True wenn eine Zeile mit 'key =' existiert (unterscheidet 'n/a'
        von einer fehlenden Ausgabezeile)."""
        prefix = key + " ="
        return any(line.startswith(prefix) for line in text.splitlines())

    SLOT_KEYS = ["a", "c", "e", "g", "r", "f_r", "h_r", "q_r", "phi_r", "F_r",
                 "p_r", "a1", "a4", "a3", "a3closed", "residual"]
    DERIV_KEYS = ["Dq", "dphi", "dp", "D_a1", "D_a4",
                  "deriv_formel", "deriv_direkt", "deriv_diff"]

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

    source = (ROOT.parent / "beweise-repo/eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean").read_text(encoding="utf-8")
    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/e067b2a3radial_a1.jsonl").read_text(encoding="utf-8").splitlines()
    records = [json.loads(line) for line in kernel_lines if line.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module and kind", record.get("module") == MODULE and record.get("kind") == "def",
          {"module": record.get("module"), "kind": record.get("kind")})
    check("exact elaborated type",
          record.get("elaboratedType") == "(Real → Real) → (Real → Real) → Real → Real",
          record.get("elaboratedType"))
    check("exact type dependencies", record.get("typeDeps") == ["Real"], record.get("typeDeps"))
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
          record.get("axioms"))
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("proof deps contain q and the module-shared literal proof",
          "E067B2A3Radial.q" in record.get("proofDeps", [])
          and "E067B2A3Radial.F._proof_1" in record.get("proofDeps", []),
          record.get("proofDeps"))

    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"],
        )
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "desktop")
        page.goto(base + "/proofs/e067b2a3radial-a1.html", wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(1500)
        check("six individually authored steps", page.locator(".step").count() == 6, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page shows elaborated type", "(Real → Real) → (Real → Real) → Real → Real" in body)
        check("page marks profiles as hypotheses not P5 proof", "PROFILE SIND HYPOTHESEN" in body)
        check("page documents namespace uniqueness", "genau" in body and "E067B2A3Radial" in body)
        check("page states profiles are not derived from the action",
              "not a derivation of the background from the action" in body)
        lean_text = page.locator("#lean-proof").inner_text()
        snippets = [
            "noncomputable def F (φ : ℝ → ℝ) (r : ℝ) : ℝ := 2 - φ r",
            "noncomputable def q (f h : ℝ → ℝ) (r : ℝ) : ℝ := Real.sqrt (f r * h r)",
            "noncomputable def a1 (f h : ℝ → ℝ) (r : ℝ) : ℝ := -(r ^ 2) * q f h r / 2",
            "noncomputable def a4 (f h φ : ℝ → ℝ) (r : ℝ) : ℝ := F φ r * q f h r / 2",
            "theorem a3_eq_closed (f h p φ : ℝ → ℝ) : a3 f h p φ =",
            "theorem hasDerivAt_F {φ : ℝ → ℝ} {r dφ : ℝ} (hφ : HasDerivAt φ dφ r) :",
            "theorem hasDerivAt_q {f h : ℝ → ℝ} {r df dh : ℝ}",
            "theorem hasDerivAt_a3_expanded {f h p φ : ℝ → ℝ} {r df dh dp dφ : ℝ}",
            "theorem hasDerivAt_a3_profile {f h φ : ℝ → ℝ} {r df dh dφ d₂φ : ℝ}",
            "The input profiles are hypotheses; this is not a derivation of the background from the action.",
        ]
        for snippet in snippets:
            check("original Lean snippet preserved: " + snippet.split(" (")[0][:44],
                  snippet in source and snippet in lean_text)

        # --- slot explorer defaults (a=2, c=1, e=0, g=3, r=1, mode frei) ---
        text = page.locator("#slot-calc").inner_text()
        v = values(text, SLOT_KEYS)
        ref = refs(2, 1, 0, 3, 1, "frei")
        check("default mode is frei", "mode = frei" in text, text[:200])
        check("default hyp_pos is true", "hyp_pos = true" in text, text[-200:])
        for key, rkey in (("a", "a"), ("c", "c"), ("e", "e"), ("g", "g"), ("r", "r"),
                          ("f_r", "f"), ("h_r", "h"), ("q_r", "q"), ("phi_r", "phi"),
                          ("F_r", "F"), ("p_r", "p"), ("a1", "a1"), ("a4", "a4"),
                          ("a3", "a3"), ("a3closed", "a3c")):
            want = ref[rkey] if rkey in ref else Fr({"a": 2, "c": 1, "e": 0, "g": 3, "r": 1}[rkey])
            check(f"default slot {key} matches exact rational reference",
                  close(v[key], want, rel=1e-9), {"browser": v[key], "exact": str(want)})
        check("default a1 equals independent literal -3", close(v["a1"], -3, rel=0, absol=1e-12), v["a1"])
        check("default q_r equals independent literal 6", close(v["q_r"], 6, rel=0, absol=1e-12), v["q_r"])
        check("default residual numerically zero (a3_eq_closed)", abs(v["residual"]) < 1e-9, v["residual"])
        check("exact reference residual is exactly zero", ref["resid"] == 0, ref["resid"])

        # --- derivative lab defaults ---
        dtext = page.locator("#deriv-calc").inner_text()
        dv = values(dtext, DERIV_KEYS)
        for key, rkey in (("Dq", "Dq"), ("dphi", "dphi"), ("dp", "dp"), ("D_a1", "D_a1"),
                          ("D_a4", "D_a4"), ("deriv_formel", "formel"),
                          ("deriv_direkt", "direkt"), ("deriv_diff", "diff")):
            check(f"default lab {key} matches exact rational reference",
                  close(dv[key], ref[rkey], rel=1e-9), {"browser": dv[key], "exact": str(ref[rkey])})
        check("default deriv_formel equals independent literal 71/4 = 17.75",
              close(dv["deriv_formel"], Fr(71, 4), rel=0, absol=1e-9), dv["deriv_formel"])
        check("default Dq equals independent literal 5 (= 2r+a+c)",
              close(dv["Dq"], 5, rel=0, absol=1e-12), dv["Dq"])
        check("default deriv_diff numerically zero", abs(dv["deriv_diff"]) < 1e-9, dv["deriv_diff"])
        check("exact reference formel == direkt", ref["formel"] == ref["direkt"], ref["diff"])

        # --- mode toggle to profil (p = phi') ---
        page.locator("#mode-toggle").click()
        page.wait_for_timeout(300)
        text = page.locator("#slot-calc").inner_text()
        dtext = page.locator("#deriv-calc").inner_text()
        check("mode toggle switches to profil", "mode = profil" in text, text[:200])
        v = values(text, SLOT_KEYS)
        dv = values(dtext, DERIV_KEYS)
        refp = refs(2, 1, 0, 3, 1, "profil")
        check("profil mode p_r matches exact reference", close(v["p_r"], refp["p"], rel=1e-9),
              {"browser": v["p_r"], "exact": str(refp["p"])})
        check("profil mode a3 matches exact reference (0 at defaults)",
              close(v["a3"], refp["a3"], rel=1e-9), {"browser": v["a3"], "exact": str(refp["a3"])})
        check("profil mode a3 equals independent literal 0", close(v["a3"], 0, rel=0, absol=1e-12), v["a3"])
        for key, rkey in (("dp", "dp"), ("deriv_formel", "formel"), ("deriv_direkt", "direkt"),
                          ("deriv_diff", "diff")):
            check(f"profil lab {key} matches exact rational reference",
                  close(dv[key], refp[rkey], rel=1e-9), {"browser": dv[key], "exact": str(refp[rkey])})
        check("profil deriv_formel equals independent literal 12",
              close(dv["deriv_formel"], 12, rel=0, absol=1e-9), dv["deriv_formel"])

        # --- hypothesis violated preset (a=c=r=0) ---
        page.locator("#preset-hyp").click()
        page.wait_for_timeout(300)
        text = page.locator("#slot-calc").inner_text()
        dtext = page.locator("#deriv-calc").inner_text()
        check("hyp preset shows hyp_pos = false", "hyp_pos = false" in text, text[-200:])
        v = values(text, SLOT_KEYS)
        dv = values(dtext, DERIV_KEYS)
        for key in ("a1", "a4", "a3", "a3closed", "residual", "q_r"):
            check(f"hyp violated: slot {key} is zero", abs(v[key]) < 1e-12, v[key])
        for key in ("Dq", "D_a1", "D_a4", "deriv_formel", "deriv_direkt", "deriv_diff"):
            check(f"hyp violated: lab {key} line present and n/a",
                  has_line(dtext, key) and dv[key] is None,
                  {"value": dv[key], "line_present": has_line(dtext, key)})
        check("hyp violated: dp (profile slope) still displayed", dv["dp"] is not None, dv["dp"])
        check("hyp violated: n/a explanation present", "Voraussetzung" in dtext, dtext[:300])

        # --- second parameter set (a=1, c=3, e=2, g=1, r=2, frei) ---
        page.locator("#preset-default").click()
        page.wait_for_timeout(200)
        if "mode = profil" in page.locator("#slot-calc").inner_text():
            page.locator("#mode-toggle").click()
            page.wait_for_timeout(200)
        set_range(page, "#pa", 1); set_range(page, "#pc", 3)
        set_range(page, "#pe", 2); set_range(page, "#pg", 1); set_range(page, "#pr", 2)
        page.wait_for_timeout(300)
        v = values(page.locator("#slot-calc").inner_text(), SLOT_KEYS)
        dv = values(page.locator("#deriv-calc").inner_text(), DERIV_KEYS)
        ref2 = refs(1, 3, 2, 1, 2, "frei")
        for key, rkey in (("q_r", "q"), ("a1", "a1"), ("a3", "a3"), ("a3closed", "a3c")):
            check(f"second set slot {key} matches exact rational reference",
                  close(v[key], ref2[rkey], rel=1e-9), {"browser": v[key], "exact": str(ref2[rkey])})
        check("second set q_r equals independent literal 15", close(v["q_r"], 15, rel=0, absol=1e-12), v["q_r"])
        check("second set a3 equals independent literal 120", close(v["a3"], 120, rel=0, absol=1e-9), v["a3"])
        check("second set residual numerically zero", abs(v["residual"]) < 1e-9, v["residual"])
        for key, rkey in (("Dq", "Dq"), ("deriv_formel", "formel"), ("deriv_direkt", "direkt"),
                          ("deriv_diff", "diff")):
            check(f"second set lab {key} matches exact rational reference",
                  close(dv[key], ref2[rkey], rel=1e-9), {"browser": dv[key], "exact": str(ref2[rkey])})
        check("second set deriv_formel equals independent literal 244",
              close(dv["deriv_formel"], 244, rel=0, absol=1e-9), dv["deriv_formel"])

        # --- slider extremes (all 5, frei) ---
        page.locator("#preset-default").click()
        page.wait_for_timeout(200)
        set_range(page, "#pa", 5); set_range(page, "#pc", 5)
        set_range(page, "#pe", 5); set_range(page, "#pg", 5); set_range(page, "#pr", 5)
        page.wait_for_timeout(300)
        v = values(page.locator("#slot-calc").inner_text(), SLOT_KEYS)
        dv = values(page.locator("#deriv-calc").inner_text(), DERIV_KEYS)
        refx = refs(5, 5, 5, 5, 5, "frei")
        for key, rkey in (("q_r", "q"), ("a1", "a1"), ("a3", "a3"), ("a3closed", "a3c")):
            check(f"extreme slot {key} matches exact rational reference",
                  close(v[key], refx[rkey], rel=1e-9), {"browser": v[key], "exact": str(refx[rkey])})
        check("extreme residual small relative to magnitude (a3_eq_closed)",
              abs(v["residual"]) <= 1e-9 * max(1.0, abs(v["a3"])),
              {"residual": v["residual"], "a3": v["a3"]})
        for key, rkey in (("deriv_formel", "formel"), ("deriv_direkt", "direkt")):
            check(f"extreme lab {key} matches exact rational reference",
                  close(dv[key], refx[rkey], rel=1e-9), {"browser": dv[key], "exact": str(refx[rkey])})
        check("extreme deriv_diff small relative to magnitude",
              abs(dv["deriv_diff"]) <= 1e-9 * max(1.0, abs(dv["deriv_formel"])),
              {"diff": dv["deriv_diff"], "formel": dv["deriv_formel"]})

        # --- proof player ---
        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(1500)
        check("player starts at step one", "Schritt 1/6" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        check("player advances to ring-identity step",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and "a3_eq_closed" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player reaches sqrt-chain-rule step with hypothesis preset",
              "Schritt 3/6" in page.locator("#step-count").inner_text()
              and "hyp_pos = false" in page.locator("#slot-calc").inner_text())
        dv = values(page.locator("#deriv-calc").inner_text(), DERIV_KEYS)
        check("step-3 preset: lab shows n/a under violated hypothesis", dv["Dq"] is None, dv["Dq"])
        page.locator("#next").click()
        check("player reaches expanded-derivative step with defaults restored",
              "Schritt 4/6" in page.locator("#step-count").inner_text()
              and "hyp_pos = true" in page.locator("#slot-calc").inner_text())
        dv = values(page.locator("#deriv-calc").inner_text(), DERIV_KEYS)
        check("step-4 preset: deriv_formel equals exact 71/4",
              close(dv["deriv_formel"], Fr(71, 4), rel=1e-9), dv["deriv_formel"])
        page.locator("#next").click()
        check("player reaches profile step with profil mode",
              "Schritt 5/6" in page.locator("#step-count").inner_text()
              and "mode = profil" in page.locator("#slot-calc").inner_text())
        dv = values(page.locator("#deriv-calc").inner_text(), DERIV_KEYS)
        check("step-5 preset: deriv_formel equals exact 12",
              close(dv["deriv_formel"], 12, rel=1e-9), dv["deriv_formel"])
        page.locator("#next").click()
        check("player reaches scope step",
              "Schritt 6/6" in page.locator("#step-count").inner_text()
              and "Gegenprobe" in page.locator("#sync-note").inner_text())
        page.locator("#prev").click()
        check("player moves backwards", "Schritt 5/6" in page.locator("#step-count").inner_text())
        set_range(page, "#pr", 4)
        page.locator("#next").click()
        check("manual parameter is not overwritten",
              close(values(page.locator("#slot-calc").inner_text(), SLOT_KEYS)["r"], 4, rel=0, absol=1e-12),
              page.locator("#slot-calc").inner_text()[:200])
        page.locator("#reset").click()
        check("player reset works", "Schritt 1/6" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        pv = values(page.locator("#slot-calc").inner_text(), SLOT_KEYS)
        check("player preset values applied after reset (step 2: defaults)",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and pv["a"] == 2 and pv["c"] == 1 and pv["r"] == 1,
              {"step": page.locator("#step-count").inner_text(), "a": pv["a"], "r": pv["r"]})

        page.locator("#preset-default").click()
        page.wait_for_timeout(300)
        page.locator("#explorer-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "e067b2a3radial-a1-slots-desktop.png"), full_page=False)
        report["screenshots"].append("e067b2a3radial-a1-slots-desktop.png")
        page.locator("#deriv-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "e067b2a3radial-a1-deriv-desktop.png"), full_page=False)
        report["screenshots"].append("e067b2a3radial-a1-deriv-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/proofs/e067b2a3radial-a1.html", wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#preset-hyp").click()
        mobile.wait_for_timeout(300)
        check("mobile preset updates mathematics",
              "hyp_pos = false" in mobile.locator("#slot-calc").inner_text(),
              mobile.locator("#slot-calc").inner_text()[-200:])
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "e067b2a3radial-a1-mobile.png"), full_page=False)
        report["screenshots"].append("e067b2a3radial-a1-mobile.png")
        browser.close()

    _write_report()
    print(json.dumps({"ok": report["ok"], "checks": len(report["checks"]),
                      "consoleErrors": report["consoleErrors"], "pageErrors": report["pageErrors"],
                      "responseErrors": report["responseErrors"], "report": str(out / "report.json")}, indent=2))
    if not report["ok"]:
        raise SystemExit(1)


if __name__ == "__main__":
    try:
        main()
    except AssertionError:
        raise  # check() hat den Report bereits incrementell persistiert
    except Exception as exc:
        # Unerwartete Exception ausserhalb von check() (z. B. Playwright-Timeout,
        # fehlender Locator, JSON-Parse-Fehler): Report mit Kontext persistieren,
        # damit das Protokoll nicht verloren geht.
        rep = getattr(main, "report", None)
        outdir = getattr(main, "out", None)
        if rep is not None and outdir is not None:
            rep["failure"] = f"unexpected {type(exc).__name__}: {exc}"
            rep["ok"] = False
            (outdir / "report.json").write_text(
                json.dumps(rep, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        raise
