#!/usr/bin/env python3
"""Browser and independent mathematics checks for the individual TotDeriv.a1
projekte-version page (queue item a1-3949f7f4d5, file version 3195a7bc…).

Usage: python3 scripts/qa_totderiv_a1_3195a7bc_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently with exact rational arithmetic
(fractions.Fraction) for all rational parameter sets; the phi preset uses an
mpmath reference. The browser values come from the page's own JS double
arithmetic, so comparisons use rel=1e-9.

Honesty checks are first-class: the page must document that the projekte
file version does NOT compile as a whole (9 errors in proof scripts, lines
78-186, none in the slot definition lines 99-102), must not claim any
compile/replay/nanoda success for this version, and must attribute the
defects to the correct theorems. The expected defect table below is an
independent re-implementation from the original source and the versioned
compile log; the QA additionally parses the compile log itself and asserts
the error-line set matches exactly.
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
PAGE = "proofs/totderiv-a1-3195a7bc.html"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"

mp.dps = 50
PHI = (1 + mpsqrt(5)) / 2

# Independent expected defect table for the projekte file version
# (3195a7bc…), derived from the original source and the fresh compile
# attempt. status: 'intakt' | 'defekt'; errors: compile error lines.
EXPECTED_VERSION = {
    "zero": ("zero'", 29, "intakt", []),
    "one": ("one", 34, "intakt", []),
    "nat_const": ("nat_const", 39, "intakt", []),
    "neg_one": ("neg_one", 49, "intakt", []),
    "const_mul": ("const_mul", 57, "intakt", []),
    "inv_const": ("inv_const", 63, "intakt", []),
    "div_two": ("div_two", 74, "defekt", [78, 80]),
    "div_four": ("div_four", 84, "defekt", [88]),
    "sq": ("sq", 93, "intakt", []),
    "a3_eq_closed": ("a3_eq_closed", 105, "intakt", []),
    "deriv_scale_q1": ("deriv_scale_q1", 110, "defekt", [116]),
    "deriv_scale_q2": ("deriv_scale_q2", 122, "defekt", [128, 131]),
    "deriv_a3_prule": ("deriv_a3_prule", 135, "defekt", [151]),
    "deriv_a3_eq_closed": ("deriv_a3_eq_closed", 157, "intakt", []),
    "deriv_a3closed_explicit": ("deriv_a3closed_explicit", 163, "defekt", [168]),
    "deriv_forms_consistent": ("deriv_forms_consistent", 177, "defekt", [186]),
}
ALL_ERROR_LINES = sorted({l for _, _, _, errs in EXPECTED_VERSION.values() for l in errs})
SLOT_DEF_LINES = {99, 100, 101, 102}


def slot_refs(r, p, F, q):
    """Exact rational slot values (a3_eq_closed: a3 == a3closed).

    Independent re-implementation of the Lean definitions (byte-identical
    across all three file versions); not imported from the page JS."""
    r, p, F, q = Fr(r), Fr(p), Fr(F), Fr(q)
    a1 = -r * r * q / 2
    a4 = F * q / 2
    a3 = -p * a1 / 2 - r * a4
    a3c = q * (p * r * r / 4 - r * F / 2)
    return {"a1": a1, "a4": a4, "a3": a3, "a3closed": a3c, "residual": a3 - a3c}


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"base": base, "checks": [], "consoleErrors": [], "pageErrors": [],
              "responseErrors": [], "screenshots": []}
    main.report = report  # exposed for the __main__ wrapper (unexpected exceptions)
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
        _write_report()
        if not condition:
            report["failure"] = name
            _write_report()
            raise AssertionError(f"{name}: {detail}")

    def close(actual, wanted, rel=1e-9, absol=1e-12):
        return actual is not None and math.isclose(actual, float(wanted), rel_tol=rel, abs_tol=absol)

    def field(text, key):
        """First number token after the first '=' on the line starting with
        'key ='. First-token only: later numbers in explanatory parentheses
        must not leak into the value (a parser bug the radial QA once caught)."""
        prefix = key + " ="
        for line in text.splitlines():
            if line.startswith(prefix):
                rest = line[len(prefix):]
                match = re.search(NUMBER, rest)
                return float(match.group(0)) if match else None
        return None

    def has_line(text, key):
        prefix = key + " ="
        return any(line.startswith(prefix) for line in text.splitlines())

    def values(text, keys):
        return {k: field(text, k) for k in keys}

    SLOT_KEYS = ["r", "p", "F", "q", "a1", "a4", "a3", "a3closed", "residual"]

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

    # --- static evidence checks (independent of the browser) ---
    source = (ROOT.parent / "beweise-repo/projekte/mathverify/Mathverify/E067B2A3Derivative.lean").read_text(encoding="utf-8")
    compile_log = (ROOT / "data/proof-atlas/evidence/a1_totderiv_projekte_91657a9/compile-attempt-E067B2A3Derivative.log").read_text(encoding="utf-8")
    log_error_lines = sorted({int(m.group(1)) for m in re.finditer(r"E067B2A3Derivative\.lean:(\d+):\d+: error", compile_log)})
    check("compile log error lines match independent expectation",
          log_error_lines == ALL_ERROR_LINES, {"log": log_error_lines, "expected": ALL_ERROR_LINES})
    check("no compile error in slot definition lines 99-102",
          not (set(log_error_lines) & SLOT_DEF_LINES), log_error_lines)
    check("compile errors exist after the slot definitions (processing continued)",
          any(l > 102 for l in log_error_lines), log_error_lines)

    # pair-specific statement-comparison evidence (review finding: the global
    # one-line fresh log alone does not evidence the 21/0 claims)
    cmp_entry = json.loads((ROOT / "data/proof-atlas/evidence/a1_totderiv_projekte_91657a9/statement-comparison-entry.json").read_text(encoding="utf-8"))
    stored = cmp_entry["storedEntry"]
    check("statement-comparison entry: 21 declarations, 0 deviations, proof-only",
          stored.get("deklarationen") == 21 and stored.get("abweichungen") == []
          and stored.get("korrekturarten") == ["Beweis"]
          and stored.get("entfernt") == [] and stored.get("hinzugefuegt") == [],
          {k: stored.get(k) for k in ("deklarationen", "abweichungen", "korrekturarten")})
    check("statement-comparison entry: original hash matches this file version",
          stored.get("sha256_original") == "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a",
          stored.get("sha256_original"))
    excerpt_note = (ROOT / "data/proof-atlas/evidence/a1_totderiv_projekte_91657a9/minimal-excerpt-compile-note.txt").read_text(encoding="utf-8")
    check("minimal-excerpt positive evidence note documents exit code 0",
          "Exit-Code: 0" in excerpt_note and "olean SHA-256" in excerpt_note)
    check("minimal-excerpt note states it is no replacement for the full compile",
          "KEIN Ersatz" in excerpt_note)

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
        page.goto(base + "/" + PAGE, wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(1500)
        check("six individually authored steps", page.locator(".step").count() == 6, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page shows elaborated type", "Real → Real → Real" in body)
        check("page shows queue item id", "a1-3949f7f4d5" in body)
        check("page shows full source hash",
              "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a" in body)

        # --- honesty markers ---
        badge = page.locator("header .badge").inner_text()
        check("badge states the file does not compile", "KOMPILIERT NICHT" in badge, badge)
        check("badge does not claim STRENG_NANODA for this version",
              "STRENG_NANODA" not in badge, badge)
        check("page documents VORLAGE_GEPRUEFT status for this version",
              "VORLAGE_GEPRUEFT" in body)
        check("page documents byte-identity of the declaration",
              "byte-identisch" in body)
        check("page links the korektur version page", "totderiv-a1.html" in body)
        html_source = page.content()
        check("page links the pair-specific statement-comparison entry",
              'href="../data/proof-atlas/evidence/a1_totderiv_projekte_91657a9/statement-comparison-entry.json"' in html_source)
        check("page links the minimal-excerpt positive-evidence note",
              'href="../data/proof-atlas/evidence/a1_totderiv_projekte_91657a9/minimal-excerpt-compile-note.txt"' in html_source)
        check("page lists all nine compile error lines in the version status",
              all(str(l) in body for l in ALL_ERROR_LINES),
              [l for l in ALL_ERROR_LINES if str(l) not in body])
        check("page states the errors are exclusively in proof scripts",
              "ausschließlich in Theorem-Beweisskripten" in body or "Beweisskripten" in body)
        check("page states no compile success is claimed for this version",
              "kein" in body.lower() and ("Compile" in body or "kompiliert" in body.lower()))
        # every STRENG_NANODA occurrence must be tied to the korektur version
        streng_contexts = [m.start() for m in re.finditer("STRENG_NANODA", body)]
        def streng_ok(i):
            window = body[max(0, i - 200):i + 200]
            if "7d005c89" in window or "Korrekturfassung" in window:
                return True
            # honest negation: "kein STRENG_NANODA-Status dieser Fassung"
            before = body[max(0, i - 60):i]
            return "kein" in before
        ok_context = all(streng_ok(i) for i in streng_contexts)
        check("every STRENG_NANODA mention is tied to the korektur version or honestly negated",
              ok_context, len(streng_contexts))

        # --- embedded original source must be byte-true to the projekte file ---
        lean_text = page.locator("#lean-proof").inner_text()
        check("embedded Lean source equals the projekte original (modulo trailing newline)",
              lean_text.rstrip("\n") == source.rstrip("\n"),
              {"page_len": len(lean_text), "source_len": len(source)})
        snippets = [
            "noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2",
            "theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by",
            "  simp only []",
            "  rw [h3, T.hadd, hs, h1, h2]",
            "  rw [T.hadd]",
            "  rw [h1]",
            "#print axioms TotDeriv.deriv_forms_consistent",
        ]
        for snippet in snippets:
            check("original Lean snippet preserved: " + snippet.strip()[:44],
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
        check("default residual numerically zero (a3_eq_closed statement)",
              abs(v["residual"]) < 1e-9, v["residual"])
        check("exact reference residual is exactly zero", ref["residual"] == 0, ref["residual"])
        check("slot output marks values as illustration not proof",
              "kein Beweis" in text, text[-120:])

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
        check("extreme residual small relative to magnitude (a3_eq_closed statement)",
              abs(v["residual"]) <= 1e-9 * max(1.0, abs(v["a3"])),
              {"residual": v["residual"], "a3": v["a3"]})

        # --- version comparator: all 16 theorem buttons ---
        page.locator("#preset-default").click()
        page.wait_for_timeout(200)
        for key, (name, line, status, errors) in EXPECTED_VERSION.items():
            page.locator(f'.thm-btn[data-thm="{key}"]').click()
            page.wait_for_timeout(120)
            vc = page.locator("#version-calc").inner_text()
            check(f"comparator {name}: sentence and line shown",
                  f"Satz: {name} (Zeile {line})" in vc, vc.splitlines()[0] if vc else "")
            check(f"comparator {name}: statement identity claimed",
                  "Aussage: in beiden Fassungen identisch" in vc)
            if status == "defekt":
                check(f"comparator {name}: marked DEFEKT", "DEFEKT" in vc, vc)
                check(f"comparator {name}: error lines {errors} shown",
                      f"Fehlerzeilen: {', '.join(str(e) for e in errors)}" in vc, vc)
                check(f"comparator {name}: error kind described", "Fehlerart:" in vc, vc)
            else:
                check(f"comparator {name}: marked intakt", "intakt" in vc and "DEFEKT" not in vc, vc)
                check(f"comparator {name}: no error lines", "Fehlerzeilen: keine" in vc, vc)
            check(f"comparator {name}: verified proof referenced in korektur version",
                  "Korrekturfassung 7d005c89" in vc and "totderiv-a1.html" in vc, vc)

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
              and "div_two" in page.locator("#sync-note").inner_text())
        page.locator("#next").click(); page.locator("#next").click(); page.locator("#next").click()
        check("player reaches consistency step",
              "Schritt 6/6" in page.locator("#step-count").inner_text()
              and "168" in page.locator("#sync-note").inner_text())
        page.locator("#prev").click()
        check("player moves backwards", "Schritt 5/6" in page.locator("#step-count").inner_text())
        set_range(page, "#r", 7)
        page.locator("#next").click()
        check("manual parameter is not overwritten",
              close(values(page.locator("#slot-calc").inner_text(), SLOT_KEYS)["r"], 7, rel=0, absol=1e-12),
              page.locator("#slot-calc").inner_text())
        page.locator("#reset").click()
        check("player reset works", "Schritt 1/6" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        pv = values(page.locator("#slot-calc").inner_text(), SLOT_KEYS)
        check("player preset values applied after reset (step 2: r=2, p=3, F=1, q=4)",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and pv["r"] == 2 and pv["p"] == 3 and pv["F"] == 1 and pv["q"] == 4,
              {"step": page.locator("#step-count").inner_text(), "r": pv["r"], "q": pv["q"]})

        page.locator("#preset-default").click()
        page.wait_for_timeout(300)
        page.locator("#explorer-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "totderiv-3195-slots-desktop.png"), full_page=False)
        report["screenshots"].append("totderiv-3195-slots-desktop.png")
        page.locator('.thm-btn[data-thm="deriv_a3_prule"]').click()
        page.wait_for_timeout(200)
        page.locator("#version-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "totderiv-3195-version-desktop.png"), full_page=False)
        report["screenshots"].append("totderiv-3195-version-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#preset-zero").click()
        mobile.wait_for_timeout(300)
        mvals = values(mobile.locator("#slot-calc").inner_text(), SLOT_KEYS)
        check("mobile preset updates mathematics",
              abs(mvals["a1"]) < 1e-12 and mvals["q"] == 0,
              {"browser": mvals["a1"], "q": mvals["q"]})
        mobile.locator('.thm-btn[data-thm="div_two"]').click()
        mobile.wait_for_timeout(200)
        check("mobile comparator works", "DEFEKT" in mobile.locator("#version-calc").inner_text())
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "totderiv-3195-mobile.png"), full_page=False)
        report["screenshots"].append("totderiv-3195-mobile.png")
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
