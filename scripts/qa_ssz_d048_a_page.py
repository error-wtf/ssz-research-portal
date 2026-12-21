#!/usr/bin/env python3
"""Browser and independent mathematics checks for the individual SSZ.D048.a page.

Usage: python3 scripts/qa_ssz_d048_a_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently with mpmath at 80 decimal digits;
the browser values come from the page's own JS real arithmetic, and the static
20-decimal examples table is compared string-exact against correctly rounded
80-digit references.
"""

import json
import math
import os
import re
import sys
from pathlib import Path

from mpmath import cos, exp, log, mp, mpf, pi, sin, sqrt
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NAME = "SSZ.D048.a"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"

mp.dps = 80
PHI = (1 + sqrt(5)) / 2
A = PHI / (2 * pi)
B = 2 * log(PHI) / pi


def fmt20(x):
    """Round an mpf correctly to exactly 20 decimal places (half-up on the
    correctly rounded 60-significant-digit representation)."""
    from decimal import ROUND_HALF_UP, Decimal
    d = Decimal(mp.nstr(x, 60))
    return str(d.quantize(Decimal(1).scaleb(-20), rounding=ROUND_HALF_UP))


def table_refs():
    """Correctly rounded 20-decimal references for the static examples table,
    computed independently at 80 digits (no derivation from display strings)."""
    r_pi = exp(A * pi)
    r_2pi = exp(A * 2 * pi)
    s = sqrt(1 + A * A)
    return [
        fmt20(PHI),
        fmt20(A),
        fmt20(B),
        fmt20(exp(PHI / 4)),
        fmt20(r_pi),
        fmt20(r_2pi),
        fmt20(s * r_pi),          # speed(a,0,pi)
        fmt20(1 / (s * r_pi)),     # curvature(a,0,pi)
        fmt20(s / A * (r_2pi - r_pi)),  # arc pi->2pi
    ]


def refs(k, t):
    """Independent 50-digit reference values at growth parameter k, angle t (o=0)."""
    k, t = mpf(k), mpf(t)
    rad = exp(k * t)
    return {
        "r": float(rad),
        "X": float(rad * cos(t)),
        "Y": float(rad * sin(t)),
        "growth_quarter": float(exp(k * pi / 2)),
        "growth_half": float(exp(k * pi)),
        "growth_full": float(exp(k * 2 * pi)),
        "speed": float(rad * sqrt(1 + k * k)),
        "curvature": float(1 / (rad * sqrt(1 + k * k))),
        "arc": float(sqrt(1 + k * k) / k * (rad - 1)) if k != 0 else None,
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

    CALC_KEYS = ["phi", "a", "b", "k", "t", "r", "X", "Y",
                 "growth_quarter", "growth_half", "growth_full"]
    QUARTER_KEYS = ["quarter_A", "quarter_B", "modelB_factor"]
    METRIC_KEYS = ["speed", "curvature", "arc"]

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

    source = (ROOT.parent / "beweise-repo/forschung/ssz/originale/Spirale.lean").read_text(encoding="utf-8")
    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/ssz_d048_a.jsonl").read_text(encoding="utf-8").splitlines()
    records = [json.loads(line) for line in kernel_lines if line.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module and kind", record.get("module") == "Spirale" and record.get("kind") == "def",
          {"module": record.get("module"), "kind": record.get("kind")})
    check("exact elaborated type", record.get("elaboratedType") == "Real", record.get("elaboratedType"))
    check("exact type dependencies", record.get("typeDeps") == ["Real"], record.get("typeDeps"))
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
          record.get("axioms"))
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("proof deps contain phi and pi",
          "SSZ.D048.phi" in record.get("proofDeps", []) and "Real.pi" in record.get("proofDeps", []),
          record.get("proofDeps"))

    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"],
        )
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "desktop")
        page.goto(base + "/proofs/ssz-d048-a.html", wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(1500)
        check("six individually authored steps", page.locator(".step").count() == 6, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page shows elaborated type", "Real" in body)
        check("page marks mathematical identity not physics proof", "KEIN PHYSIK-NACHWEIS" in body)
        check("page states SSZ scope separation", "Modellannahme" in body and "empirische Bestätigung" in body)
        lean_text = page.locator("#lean-proof").inner_text()
        snippets = [
            "def phi : ℝ := (1 + √5) / 2",
            "def a : ℝ := phi / (2 * π)",
            "def b : ℝ := 2 * log phi / π",
            "def r (k o t : ℝ) := exp (k * (t - o))",
            "theorem phi_bounds : 16129 / 10000 < phi ∧ phi < 162 / 100 := by",
            "theorem slopes : 0 < a ∧ a < b := by",
            "theorem printed : r a 0 0 = 1 ∧ r a 0 π = exp (phi/2) ∧ r a 0 (2*π) = exp phi ∧",
            "theorem modelB : r b π t = phi ^ (2*(t-π)/π) := by",
            "theorem speed_eq : speed k o t = r k o t * √(1+k^2) := by",
            "theorem curvature_eq : curvature k o t = (r k o t * √(1+k^2))⁻¹ := by",
        ]
        for snippet in snippets:
            check("original Lean snippet preserved: " + snippet.split(" (")[0][:44],
                  snippet in source and snippet in lean_text)

        # --- static 20-decimal examples table vs independent 80-digit reference ---
        html = page.content()
        cells = re.findall(r"<td>(\d+\.\d{20})</td>", html)
        expected = table_refs()
        check("examples table has exactly 9 twenty-decimal cells", len(cells) == 9, len(cells))
        labels = ["phi", "a", "b", "exp(phi/4)", "exp(phi/2)=r(a,0,pi)", "exp(phi)=r(a,0,2pi)",
                  "speed(a,0,pi)", "curvature(a,0,pi)", "arc pi->2pi"]
        for label, got, want in zip(labels, cells, expected):
            check(f"20-decimal table value correct: {label}", got == want,
                  {"page": got, "reference": want})

        # attribution: printed covers t in {0, pi, 2pi}; exp(phi/4) at t=pi/2 is
        # attributed to the definition plus quarters, not to printed
        check("attribution: exp(phi/4) at t=pi/2 not credited to printed alone",
              "folgt direkt aus der Definition" in body and "quarters" in body)

        # --- default: k = a, t = 0 ---
        text = page.locator("#calc").inner_text()
        v = values(text, CALC_KEYS)
        ref = refs(float(A), 0)
        check("default k is a", close(v["k"], float(A), rel=1e-9), v["k"])
        check("default t is 0", v["t"] == 0, v["t"])
        check("phi matches 50-digit mpmath reference", close(v["phi"], float(PHI), rel=1e-9),
              {"browser": v["phi"], "mpmath": float(PHI)})
        check("phi matches independent literal", close(v["phi"], 1.618033988749895, rel=1e-9), v["phi"])
        check("a matches mpmath reference", close(v["a"], float(A), rel=1e-9),
              {"browser": v["a"], "mpmath": float(A)})
        check("a matches independent literal", close(v["a"], 0.2575181074002419, rel=1e-9), v["a"])
        check("b matches mpmath reference", close(v["b"], float(B), rel=1e-9),
              {"browser": v["b"], "mpmath": float(B)})
        check("slopes consistency: displayed a < b", v["a"] < v["b"], {"a": v["a"], "b": v["b"]})
        check("r(k,0,0) = 1 (normalized)", close(v["r"], 1.0, rel=0, absol=1e-15), v["r"])
        check("X(0) = 1", close(v["X"], 1.0, rel=0, absol=1e-15), v["X"])
        check("Y(0) = 0", abs(v["Y"]) < 1e-15, v["Y"])
        check("growth_quarter matches mpmath (exp(a·π/2)=exp(φ/4))",
              close(v["growth_quarter"], ref["growth_quarter"], rel=1e-9),
              {"browser": v["growth_quarter"], "mpmath": ref["growth_quarter"]})
        check("growth_quarter matches independent literal exp(φ/4)",
              close(v["growth_quarter"], 1.4985657697285068, rel=1e-9), v["growth_quarter"])
        check("growth_half matches mpmath (exp(φ/2), printed)",
              close(v["growth_half"], ref["growth_half"], rel=1e-9),
              {"browser": v["growth_half"], "mpmath": ref["growth_half"]})
        check("growth_half matches independent literal",
              close(v["growth_half"], 2.245699366201992, rel=1e-9), v["growth_half"])
        check("growth_full matches mpmath (exp(φ), printed)",
              close(v["growth_full"], ref["growth_full"], rel=1e-9),
              {"browser": v["growth_full"], "mpmath": ref["growth_full"]})
        check("growth_full matches independent literal",
              close(v["growth_full"], 5.043165643360029, rel=1e-9), v["growth_full"])

        # --- quarters panel ---
        qtext = page.locator("#quarters-calc").inner_text()
        qv = values(qtext, QUARTER_KEYS)
        check("quarter_A matches mpmath exp(φ/4)", close(qv["quarter_A"], float(exp(PHI / 4)), rel=1e-9),
              {"browser": qv["quarter_A"], "mpmath": float(exp(PHI / 4))})
        check("quarter_B equals phi exactly (modelB/quarters)",
              close(qv["quarter_B"], float(PHI), rel=1e-9),
              {"browser": qv["quarter_B"], "mpmath": float(PHI)})
        check("quarters inequality displayed true", "quarters_inequality = true" in qtext, qtext)
        check("quarters inequality holds numerically", qv["quarter_A"] < qv["quarter_B"],
              {"A": qv["quarter_A"], "B": qv["quarter_B"]})
        check("modelB_factor equals phi", close(qv["modelB_factor"], float(PHI), rel=1e-9), qv["modelB_factor"])

        # --- metric panel at t = π (k = a) ---
        set_range(page, "#t", float(pi))
        page.wait_for_timeout(300)
        mtext = page.locator("#metric-calc").inner_text()
        mv = values(mtext, METRIC_KEYS)
        ref = refs(float(A), float(pi))
        check("speed(a,0,π) matches mpmath (speed_eq)", close(mv["speed"], ref["speed"], rel=1e-9),
              {"browser": mv["speed"], "mpmath": ref["speed"]})
        check("speed matches independent literal", close(mv["speed"], 2.318966596577512, rel=1e-9), mv["speed"])
        check("curvature(a,0,π) matches mpmath (curvature_eq)",
              close(mv["curvature"], ref["curvature"], rel=1e-9),
              {"browser": mv["curvature"], "mpmath": ref["curvature"]})
        check("curvature matches independent literal",
              close(mv["curvature"], 0.4312265650897549, rel=1e-9), mv["curvature"])
        check("arc(0→π) matches mpmath (arc theorem)", close(mv["arc"], ref["arc"], rel=1e-9),
              {"browser": mv["arc"], "mpmath": ref["arc"]})
        ctext = page.locator("#calc").inner_text()
        cv = values(ctext, CALC_KEYS)
        check("r(a,0,π) matches mpmath (printed: exp(φ/2))", close(cv["r"], ref["r"], rel=1e-9),
              {"browser": cv["r"], "mpmath": ref["r"]})
        check("r(a,0,π) matches independent literal exp(φ/2)",
              close(cv["r"], 2.245699366201992, rel=1e-9), cv["r"])

        # --- preset k = b ---
        page.locator("#preset-b").click()
        page.wait_for_timeout(300)
        v = values(page.locator("#calc").inner_text(), CALC_KEYS)
        ref = refs(float(B), 0)
        check("preset k=b displayed", close(v["k"], float(B), rel=1e-9), v["k"])
        check("growth_quarter(k=b) equals phi exactly",
              close(v["growth_quarter"], float(PHI), rel=1e-9),
              {"browser": v["growth_quarter"], "phi": float(PHI)})
        check("growth_half(k=b) equals phi^2",
              close(v["growth_half"], float(PHI ** 2), rel=1e-9),
              {"browser": v["growth_half"], "phi^2": float(PHI ** 2)})
        check("growth_full(k=b) equals phi^4",
              close(v["growth_full"], float(PHI ** 4), rel=1e-9),
              {"browser": v["growth_full"], "phi^4": float(PHI ** 4)})

        # --- preset print points: k = a, t = 2π ---
        page.locator("#preset-print").click()
        page.wait_for_timeout(300)
        v = values(page.locator("#calc").inner_text(), CALC_KEYS)
        ref = refs(float(A), float(2 * pi))
        check("preset t=2π displayed", close(v["t"], float(2 * pi), rel=1e-9), v["t"])
        check("r(a,0,2π) matches mpmath (printed: exp(φ))", close(v["r"], ref["r"], rel=1e-9),
              {"browser": v["r"], "mpmath": ref["r"]})
        check("r(a,0,2π) matches independent literal exp(φ)",
              close(v["r"], 5.043165643360029, rel=1e-9), v["r"])
        check("X(a,0,2π) = r (cos 2π = 1)", close(v["X"], v["r"], rel=1e-9, absol=1e-12),
              {"X": v["X"], "r": v["r"]})
        check("Y(a,0,2π) numerically zero (sin 2π = 0)", abs(v["Y"]) < 1e-12, v["Y"])

        # --- growth ratio consistency: r(t+π/2)/r(t) = growth_quarter ---
        set_range(page, "#k", float(A))
        set_range(page, "#t", 1.0)
        page.wait_for_timeout(300)
        v1 = values(page.locator("#calc").inner_text(), CALC_KEYS)
        set_range(page, "#t", 1.0 + float(pi / 2))
        page.wait_for_timeout(300)
        v2 = values(page.locator("#calc").inner_text(), CALC_KEYS)
        check("growth ratio r(t+π/2)/r(t) equals displayed growth_quarter (growth theorem)",
              math.isclose(v2["r"] / v1["r"], v2["growth_quarter"], rel_tol=1e-9, abs_tol=1e-12),
              {"ratio": v2["r"] / v1["r"], "growth_quarter": v2["growth_quarter"]})

        # --- marker moves with t ---
        old_cx = page.locator("#t-point").get_attribute("cx")
        set_range(page, "#t", 3.0)
        page.wait_for_timeout(300)
        check("marker moves with parameter", page.locator("#t-point").get_attribute("cx") != old_cx,
              {"old": old_cx, "new": page.locator("#t-point").get_attribute("cx")})

        # --- marker geometry: outer markers farther from center than inner ones ---
        page.locator("#preset-a").click()
        page.wait_for_timeout(300)
        m0cx = float(page.locator("#m0").get_attribute("cx"))
        m2cx = float(page.locator("#m2").get_attribute("cx"))
        m3cx = float(page.locator("#m3").get_attribute("cx"))
        check("marker geometry: m3 (t=2π, r=e^φ) right of m0 (t=0, r=1) right of m2 (t=π)",
              m3cx > m0cx > m2cx, {"m0": m0cx, "m2": m2cx, "m3": m3cx})

        # --- slider extreme: k=0.5, t=2π -> r = e^π, finite and correct ---
        set_range(page, "#k", 0.5)
        set_range(page, "#t", float(2 * pi))
        page.wait_for_timeout(300)
        ev = values(page.locator("#calc").inner_text(), CALC_KEYS)
        ref = refs(0.5, float(2 * pi))
        check("slider extreme k=0.5,t=2π: r finite and matches mpmath e^π",
              math.isfinite(ev["r"]) and close(ev["r"], ref["r"], rel=1e-9),
              {"browser": ev["r"], "mpmath": ref["r"]})
        check("slider extreme r equals independent literal e^π",
              close(ev["r"], 23.140692632779267, rel=1e-9), ev["r"])

        # --- proof player ---
        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(1500)
        check("player starts at step one", "Schritt 1/6" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        check("player advances to phi_bounds step",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and "phi_bounds" in page.locator("#sync-note").inner_text())
        page.locator("#next").click(); page.locator("#next").click(); page.locator("#next").click()
        page.locator("#next").click()
        check("player reaches metric step",
              "Schritt 6/6" in page.locator("#step-count").inner_text()
              and "speed_eq" in page.locator("#sync-note").inner_text())
        page.locator("#prev").click()
        check("player moves backwards", "Schritt 5/6" in page.locator("#step-count").inner_text())
        set_range(page, "#k", 0.3)
        page.locator("#next").click()
        check("manual parameter is not overwritten",
              close(values(page.locator("#calc").inner_text(), CALC_KEYS)["k"], 0.3, rel=0, absol=1e-12),
              page.locator("#calc").inner_text())
        page.locator("#reset").click()
        check("player reset works", "Schritt 1/6" in page.locator("#step-count").inner_text())
        # reset hands parameter control back to the player: next applies the step preset
        # (after reset the player is at step 1, so three clicks reach step 4)
        page.locator("#next").click(); page.locator("#next").click()
        page.locator("#next").click()
        pv = values(page.locator("#calc").inner_text(), CALC_KEYS)
        check("player preset values applied after reset (step 4: k=a, t=2π)",
              "Schritt 4/6" in page.locator("#step-count").inner_text()
              and close(pv["k"], float(A), rel=1e-9) and close(pv["t"], float(2 * pi), rel=1e-9),
              {"step": page.locator("#step-count").inner_text(), "k": pv["k"], "t": pv["t"]})
        page.locator("#next").click()
        pv = values(page.locator("#calc").inner_text(), CALC_KEYS)
        check("player preset values applied (step 5: k=b, t=3π/2)",
              "Schritt 5/6" in page.locator("#step-count").inner_text()
              and close(pv["k"], float(B), rel=1e-9) and close(pv["t"], float(3 * pi / 2), rel=1e-9),
              {"step": page.locator("#step-count").inner_text(), "k": pv["k"], "t": pv["t"]})

        page.locator("#preset-a").click()
        page.wait_for_timeout(300)
        page.locator("#explorer-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "ssz-d048-a-spiral-desktop.png"), full_page=False)
        report["screenshots"].append("ssz-d048-a-spiral-desktop.png")
        page.locator("#metric-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "ssz-d048-a-metric-desktop.png"), full_page=False)
        report["screenshots"].append("ssz-d048-a-metric-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/proofs/ssz-d048-a.html", wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#preset-print").click()
        mobile.wait_for_timeout(300)
        mvals = values(mobile.locator("#calc").inner_text(), CALC_KEYS)
        check("mobile preset updates mathematics",
              close(mvals["r"], float(exp(PHI)), rel=1e-9),
              {"browser": mvals["r"], "mpmath": float(exp(PHI))})
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "ssz-d048-a-mobile.png"), full_page=False)
        report["screenshots"].append("ssz-d048-a-mobile.png")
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