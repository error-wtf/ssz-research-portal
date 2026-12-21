#!/usr/bin/env python3
"""Browser and independent mathematics checks for the individual Theta A page."""

import json
import math
import os
import re
import sys
from decimal import Decimal, localcontext
from pathlib import Path

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NAME = "_private.ThetaSeriesDifferentiation.0.ThetaSeriesDifferentiation.A"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"


def expected(x, n):
    y = math.exp(2 * x)
    terms = [math.exp(-math.pi * (k + 1) ** 2 * y) for k in range(n)]
    a = 1 + 2 * sum(terms)
    g1 = sum(math.pi * (k + 1) ** 2 * terms[k] for k in range(n))
    derivative = -4 * y * g1
    log10_tail = (-math.pi * y * n * n - math.log(math.pi * y * n)) / math.log(10)
    return {"y": y, "a": a, "derivative": derivative, "g1": g1,
            "w": math.exp(x / 2), "log10Tail": log10_tail}


def high_precision(x, n):
    """Independent 80-digit reference; PI is a literal, not shared with JS."""
    with localcontext() as context:
        context.prec = 80
        pi = Decimal("3.141592653589793238462643383279502884197169399375105820974944592307816406286")
        y = (Decimal(2) * Decimal(str(x))).exp()
        total = Decimal(0)
        g1 = Decimal(0)
        for k in range(n):
            c = pi * Decimal(k + 1) ** 2
            term = (-c * y).exp()
            total += term
            g1 += c * term
        return Decimal(1) + 2 * total, -4 * y * g1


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

    def value(text, label):
        match = re.search(re.escape(label) + r"\s*=\s*(" + NUMBER + ")", text, re.IGNORECASE)
        return float(match.group(1)) if match else None

    def close(actual, wanted, tolerance=1e-10):
        return actual is not None and math.isclose(actual, wanted, rel_tol=tolerance, abs_tol=tolerance)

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

    source = (ROOT.parent / "beweise-repo/eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean").read_text(encoding="utf-8")
    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/theta_a.jsonl").read_text(encoding="utf-8").splitlines()
    records = [json.loads(line) for line in kernel_lines if line.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact private kernel name", record.get("name") == NAME, record.get("name"))
    check("exact elaborated type", record.get("elaboratedType") == "Real → Complex", record.get("elaboratedType"))
    check("exact type dependencies", record.get("typeDeps") == ["Real", "Complex"], record.get("typeDeps"))
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"}, record.get("axioms"))
    check("private internal record explicitly bound", record.get("isPrivate") is True and record.get("isInternal") is True)

    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"],
        )
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "desktop")
        page.goto(base + "/proofs/theta-a.html", wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(500)
        check("five individually authored steps", page.locator(".step").count() == 5, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact private kernel name", NAME in body)
        check("page shows elaborated type", "Real → Complex" in body)
        check("page marks definition not RH proof", "KEIN RH-BEWEIS" in body)
        lean_text = page.locator("#lean-proof").inner_text()
        snippets = [
            "private noncomputable def A (x : ℝ) : ℂ := 1 + 2 * g 0 x",
            "private theorem hg (k : ℕ) (x : ℝ) : HasDerivAt (g k) (-2 * V x * g (k + 1) x) x := by",
            "private theorem hA (x : ℝ) : HasDerivAt A (-4 * V x * g 1 x) x := by",
            "private theorem weighted_eq (x : ℝ) : weightedLogTheta x = W x * A x := by",
        ]
        for snippet in snippets:
            check("original Lean snippet preserved: " + snippet.split(" (")[0], snippet in source and snippet in lean_text)

        check("default x and N", page.locator("#x").input_value() == "0" and page.locator("#n").input_value() == "80")
        text = page.locator("#calc").inner_text()
        wanted = expected(0, 80)
        check("default A80 independent value", close(value(text, "A_N(x)"), 1.086434811213, 1e-11), text)
        check("default A80 formula agreement", close(value(text, "A_N(x)"), wanted["a"], 1e-11), wanted)
        check("default derivative independent value", close(value(text, "A_N'(x)"), -0.543217405607, 1e-10), text)
        high_a, high_derivative = high_precision(0, 80)
        quantum = Decimal("0.000000000001")
        check("default A80 80-digit reference",
              Decimal(str(value(text, "A_N(x)"))) == high_a.quantize(quantum),
              {"browser": value(text, "A_N(x)"), "decimal": str(high_a)})
        check("default derivative 80-digit reference",
              Decimal(str(value(text, "A_N'(x)"))) == high_derivative.quantize(quantum),
              {"browser": value(text, "A_N'(x)"), "decimal": str(high_derivative)})
        weighted = page.locator("#weighted-calc").inner_text()
        check("weighted identity numeric agreement", close(value(weighted, "W(x)·A_N(x)"), wanted["w"] * wanted["a"], 1e-11), weighted)

        set_range(page, "#n", 12)
        text = page.locator("#calc").inner_text()
        small = expected(0, 12)
        full = expected(0, 240)
        bound = math.exp(-math.pi * small["y"] * 12 * 12) / (math.pi * small["y"] * 12)
        check("N=12 finite sum agreement", close(value(text, "A_N(x)"), small["a"], 1e-11), text)
        check("N=12 log tail bound agreement", close(value(text, "log10(A-A_N-Schranke)"), math.log10(bound), 1e-9), text)
        check("tail bound contains independently computed full sum",
              small["a"] <= full["a"] <= small["a"] + bound + 1e-12,
              {"partial": small["a"], "full": full["a"], "bound": bound})
        old_path = page.locator("#a-curve").get_attribute("d")
        set_range(page, "#x", -2)
        set_range(page, "#n", 12)
        visible_partial = expected(-2, 12)
        visible_full = expected(-2, 240)
        visible_bound = math.exp(-math.pi * visible_partial["y"] * 12 * 12) / (math.pi * visible_partial["y"] * 12)
        check("visible tail is nontrivial and contained by bound",
              visible_full["a"] - visible_partial["a"] > 1e-6
              and visible_partial["a"] <= visible_full["a"] <= visible_partial["a"] + visible_bound + 1e-12,
              {"partial": visible_partial["a"], "full": visible_full["a"],
               "visibleTail": visible_full["a"] - visible_partial["a"], "bound": visible_bound})
        set_range(page, "#n", 80)
        text = page.locator("#calc").inner_text()
        minus2 = expected(-2, 80)
        check("x=-2 A80 independent literal", close(value(text, "A_N(x)"), 7.389056098931, 1e-11), text)
        check("x=-2 formula agreement", close(value(text, "A_N(x)"), minus2["a"], 1e-11), minus2)
        check("x=-2 derivative agreement", close(value(text, "A_N'(x)"), minus2["derivative"], 1e-10), minus2)
        high_a, high_derivative = high_precision(-2, 80)
        check("x=-2 A80 80-digit reference",
              Decimal(str(value(text, "A_N(x)"))) == high_a.quantize(quantum),
              {"browser": value(text, "A_N(x)"), "decimal": str(high_a)})
        check("x=-2 derivative 80-digit reference",
              Decimal(str(value(text, "A_N'(x)"))) == high_derivative.quantize(quantum),
              {"browser": value(text, "A_N'(x)"), "decimal": str(high_derivative)})
        check("curve updates with parameters", page.locator("#a-curve").get_attribute("d") != old_path)

        set_range(page, "#x", 0)
        set_range(page, "#n", 20)
        h = 1e-5
        finite_difference = (expected(h, 20)["a"] - expected(-h, 20)["a"]) / (2 * h)
        check("derivative matches central finite difference",
              math.isclose(expected(0, 20)["derivative"], finite_difference, rel_tol=1e-7, abs_tol=1e-7),
              {"formula": expected(0, 20)["derivative"], "finiteDifference": finite_difference})

        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(300)
        check("player starts at step one", "Schritt 1/5" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        check("player advances and synchronizes series preset",
              "Schritt 2/5" in page.locator("#step-count").inner_text()
              and page.locator("#n").input_value() == "12"
              and "Restgliedschranke" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player synchronizes weighted example",
              "Schritt 3/5" in page.locator("#step-count").inner_text()
              and page.locator("#x").input_value() == "-1"
              and "weighted_eq" in page.locator("#sync-note").inner_text())
        page.locator("#next").click(); page.locator("#next").click()
        check("player reaches hA step",
              "Schritt 5/5" in page.locator("#step-count").inner_text()
              and page.locator("#x").input_value() == "-2"
              and "hA" in page.locator("#sync-note").inner_text())
        page.locator("#prev").click()
        check("player moves backwards", "Schritt 4/5" in page.locator("#step-count").inner_text())
        set_range(page, "#x", 0.5)
        page.locator("#next").click()
        check("manual parameter is not overwritten", page.locator("#x").input_value() == "0.5", page.locator("#x").input_value())
        page.locator("#reset").click()
        check("player reset works", "Schritt 1/5" in page.locator("#step-count").inner_text())

        set_range(page, "#x", 0); set_range(page, "#n", 80)
        page.locator("#series-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "theta-a-series-desktop.png"), full_page=False)
        report["screenshots"].append("theta-a-series-desktop.png")
        page.locator("#derivative-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "theta-a-desktop.png"), full_page=False)
        report["screenshots"].append("theta-a-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/proofs/theta-a.html", wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(400)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#preset-minus2").click()
        check("mobile preset updates mathematics", "x=-2.00" in mobile.locator("#calc").inner_text(), mobile.locator("#calc").inner_text())
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "theta-a-mobile.png"), full_page=False)
        report["screenshots"].append("theta-a-mobile.png")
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
