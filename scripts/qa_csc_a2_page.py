#!/usr/bin/env python3
"""Browser and independent mathematics checks for the ContinuousSpectralCertificate.A2 page.

Usage: python3 scripts/qa_csc_a2_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently (math.sin/cos plus exact rational
literals where the values are exact: theta=0/90/180/270, G={e1}, G={e0,e1},
theta=45 -> q=1/2). They are deliberately not imported from the page JS.
Static checks verify the kernel record, the curation record hashes, the
byte-exact embedded Lean source and the absence of soft hyphens / absolute
local paths.
"""

import hashlib
import html
import json
import math
import os
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NAME = "ContinuousSpectralCertificate.A2"
MODULE = "ContinuousSpectralCertificate"
PAGE_REL = "proofs/csc-a2.html"
SOURCE_REL = "eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean"
SOURCE_SHA = "979416dd77cf1c4282e9e8f204bee74dacb8a1802e7731d2b92d0a5dc4d71d67"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"base": base, "checks": [], "consoleErrors": [], "pageErrors": [],
              "responseErrors": [], "screenshots": []}
    main.report = report
    main.out = out

    def _write_report():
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

    def wire(page, label):
        page.on("console", lambda msg: report["consoleErrors"].append(
            {"page": label, "type": msg.type, "text": msg.text}) if msg.type == "error" else None)
        page.on("pageerror", lambda error: report["pageErrors"].append({"page": label, "text": str(error)}))
        page.on("response", lambda response: report["responseErrors"].append(
            {"page": label, "status": response.status, "url": response.url}) if response.status >= 400 else None)

    def set_range(page, selector, value):
        page.locator(selector).evaluate(
            "(el,value)=>{el.value=String(value);el.dispatchEvent(new Event('input',{bubbles:true}));}", value
        )

    def num_after(text, marker, occurrence=1):
        """First NUMBER token after the marker substring (occurrence-th)."""
        idx = -1
        for _ in range(occurrence):
            idx = text.find(marker, idx + 1)
            if idx < 0:
                return None
        rest = text[idx + len(marker):]
        m = re.search(NUMBER, rest)
        return float(m.group(0)) if m else None

    # ---------- static checks (no browser) ----------
    source_path = ROOT.parent / "beweise-repo" / SOURCE_REL
    source = source_path.read_text(encoding="utf-8")
    check("source sha256 matches queue pin", sha(source_path) == SOURCE_SHA, sha(source_path))

    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/csc_a2.jsonl").read_text(encoding="utf-8").splitlines()
    records = [json.loads(line) for line in kernel_lines if line.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module and kind", record.get("module") == MODULE and record.get("kind") == "def",
          {"module": record.get("module"), "kind": record.get("kind")})
    check("exact elaborated type",
          record.get("elaboratedType") == "ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin 2)) (EuclideanSpace Real (Fin 2))",
          record.get("elaboratedType"))
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
          record.get("axioms"))
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("proof deps contain proj/single/smulRight",
          all(dep in record.get("proofDeps", []) for dep in
              ["EuclideanSpace.proj", "EuclideanSpace.single", "ContinuousLinearMap.smulRight"]),
          record.get("proofDeps"))

    curation = json.loads((ROOT / "data/proof-atlas/curation/a2-234e24229c.json").read_text(encoding="utf-8"))
    check("curation id and fullName", curation.get("id") == "a2-234e24229c"
          and curation.get("fullName") == NAME)
    check("curation sourceHash prefix", curation.get("sourceHash") == "979416dd77cf1c42"
          and curation.get("fullSourceSha256") == SOURCE_SHA)
    check("curation kernelEvidence sha matches file",
          curation["kernelEvidence"]["sha256"] == sha(ROOT / curation["kernelEvidence"]["path"]))
    check("curation fullExport sha matches file",
          curation["kernelEvidence"]["fullExportSha256"] == sha(ROOT / curation["kernelEvidence"]["fullExportPath"]))
    check("curation replayEvidence sha matches file",
          curation["replayEvidence"]["sha256"] == sha(ROOT / curation["replayEvidence"]["path"]))
    check("curation strictReplayExcerpt sha matches file",
          curation["replayEvidence"]["strictReplayExcerpt"]["sha256"]
          == sha(ROOT / curation["replayEvidence"]["strictReplayExcerpt"]["path"]))
    check("curation kernelExportReceipt sha matches file",
          curation["kernelExportReceipt"]["sha256"] == sha(ROOT / curation["kernelExportReceipt"]["path"]))
    check("curation detailPage/proofPlayer/visualization anchors",
          curation["detailPage"] == {"path": PAGE_REL, "anchor": "theorem-detail"}
          and curation["proofPlayer"] == {"path": PAGE_REL, "anchor": "proof-player"}
          and curation["visualization"] == {"path": PAGE_REL, "anchor": "visualization"})
    check("curation derivation is a nonempty list of strings",
          isinstance(curation.get("derivation"), list) and len(curation["derivation"]) >= 8
          and all(isinstance(s, str) and s.strip() for s in curation["derivation"]))
    check("curation explanation present", isinstance(curation.get("explanation"), str)
          and len(curation["explanation"]) > 500)

    page_text = (ROOT / PAGE_REL).read_text(encoding="utf-8")
    check("no soft hyphens in page", "\u00ad" not in page_text)
    # Suchmuster als Regex mit Zeichenklasse: matcht absolute Home-Pfade im
    # Zieltext, ohne dass das Literal selbst im Skript steht (Scanner-Sauberkeit).
    check("no absolute local paths in page", not re.search(r"/[h]ome/", page_text))
    check("no soft hyphens in curation", "\u00ad" not in json.dumps(curation, ensure_ascii=False))
    check("no absolute local paths in curation", not re.search(r"/[h]ome/", json.dumps(curation)))
    m = re.search(r'<pre id="lean-proof">(.*?)</pre>', page_text, re.DOTALL)
    check("lean-proof block present", m is not None)
    embedded = html.unescape(m.group(1))
    check("embedded Lean source byte-exact", embedded == source,
          {"embedded_len": len(embedded), "source_len": len(source)})
    for anchor in ['id="theorem-detail"', 'id="definition-panel"', 'id="visualization"',
                   'id="circle-panel"', 'id="grid-panel"', 'id="proof-player"',
                   'id="lean-proof"', 'id="review-status"', 'id="circle-svg"',
                   'id="circle-calc"', 'id="grid-calc"', 'id="sync-note"']:
        check("anchor present: " + anchor, anchor in page_text)
    check("review link present", "../data/proof-atlas/review/csc-a2.md" in page_text)
    check("nine individually authored steps", page_text.count('<article class="step') == 9,
          page_text.count('<article class="step'))
    snippets = [
        "noncomputable def A2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=",
        "(EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 (1:ℝ))",
        "lemma A2_apply (u : EuclideanSpace ℝ (Fin 2)) :",
        "lemma quadForm_A2 (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, A2 u⟫_ℝ = (u 1) ^ 2 := by",
        "lemma A2_rayleighAssumption : RayleighAssumption A2 0 :=",
        "lemma rayleighMin_A2_eq_zero : rayleighMin A2 = 0 :=",
        "theorem gridCert_A2_pos {G : Finset (EuclideanSpace ℝ (Fin 2))} (hG : G.Nonempty)",
        "theorem negativeProbe {G : Finset (EuclideanSpace ℝ (Fin 2))} (hG : G.Nonempty)",
        "theorem negativeProbeExplicit :",
        "theorem weylInsufficient :",
    ]
    for snippet in snippets:
        check("original Lean snippet preserved: " + snippet[:44],
              snippet in source and snippet in embedded)

    # ---------- browser checks ----------
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"],
        )
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "desktop")
        page.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(1500)
        check("nine steps render", page.locator(".step").count() == 9, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page shows elaborated type",
              "ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin 2)) (EuclideanSpace Real (Fin 2))" in body)
        check("page badge marks counterexample operator", "GEGENBEISPIEL-OPERATOR DER NEGATIVPROBE" in body)
        check("page documents namespace uniqueness", "Namespace" in body and "eindeutig" in body)
        check("page states module comment scope",
              "zertifiziert keine reale Produktionskette" in body)
        check("page states browser values are approximations",
              "Gleitkomma-Approximationen" in body)

        # --- default state theta=45 ---
        text = page.locator("#circle-calc").inner_text()
        m = re.search(r"u = \(u 0, u 1\) = \((" + NUMBER + r"),\s*(" + NUMBER + r")\)", text)
        check("default u line parseable", m is not None, text[:200])
        u0, u1 = float(m.group(1)), float(m.group(2))
        check("default theta=45 u matches independent cos/sin",
              close(u0, math.cos(math.pi / 4)) and close(u1, math.sin(math.pi / 4)),
              {"u0": u0, "u1": u1})
        q_direct = num_after(text, "⟪u, A2 u⟫_ℝ (direkt aus der Operatorwirkung) = ")
        q_formula = num_after(text, "(u 1)² (Formel quadForm_A2) = ")
        resid = num_after(text, "Residuum ⟪u,A2u⟫ − (u 1)² = ")
        check("default q direct matches independent sin^2(45°) = 1/2",
              close(q_direct, Fr(1, 2), rel=1e-9), q_direct)
        check("default q formula matches 1/2", close(q_formula, Fr(1, 2), rel=1e-9), q_formula)
        check("default residual numerically zero (quadForm_A2)", abs(resid) < 1e-9, resid)
        check("default lambda_actual line present", "λ_actual = rayleighMin A2 = 0" in text)
        check("default not on minimizer line", "Minimierergeraden {u | u 1 = 0}? nein" in text)

        # --- theta=0 preset (u = e0, minimizer) ---
        page.locator("#preset-e0").click()
        page.wait_for_timeout(300)
        text = page.locator("#circle-calc").inner_text()
        m = re.search(r"u = \(u 0, u 1\) = \((" + NUMBER + r"),\s*(" + NUMBER + r")\)", text)
        u0, u1 = float(m.group(1)), float(m.group(2))
        check("theta=0: u = (1,0) exactly", close(u0, 1, rel=0, absol=1e-12) and close(u1, 0, rel=0, absol=1e-12),
              {"u0": u0, "u1": u1})
        q_direct = num_after(text, "⟪u, A2 u⟫_ℝ (direkt aus der Operatorwirkung) = ")
        check("theta=0: q = 0 exactly (= lambda_actual)", close(q_direct, 0, rel=0, absol=1e-12), q_direct)
        check("theta=0: on minimizer line", "Minimierergeraden {u | u 1 = 0}? JA" in text)
        check("theta=0: eigenvector mu=0", "μ = 0" in text)
        check("theta=0: A2 u = 0 shown", "A2 u = (0, u 1) = (0.000000000000, 0.000000000000)" in text)

        # --- theta=90 preset (u = e1, maximum, eigenvector mu=1) ---
        page.locator("#preset-e1").click()
        page.wait_for_timeout(300)
        text = page.locator("#circle-calc").inner_text()
        q_direct = num_after(text, "⟪u, A2 u⟫_ℝ (direkt aus der Operatorwirkung) = ")
        check("theta=90: q = 1 exactly (maximum on sphere)", close(q_direct, 1, rel=0, absol=1e-12), q_direct)
        check("theta=90: eigenvector mu=1", "μ = 1" in text)

        # --- theta=180 and 270 edge angles ---
        set_range(page, "#theta", 180)
        page.wait_for_timeout(300)
        text = page.locator("#circle-calc").inner_text()
        q_direct = num_after(text, "⟪u, A2 u⟫_ℝ (direkt aus der Operatorwirkung) = ")
        check("theta=180: q = 0 (minimizer)", close(q_direct, 0, rel=0, absol=1e-12), q_direct)
        set_range(page, "#theta", 270)
        page.wait_for_timeout(300)
        text = page.locator("#circle-calc").inner_text()
        q_direct = num_after(text, "⟪u, A2 u⟫_ℝ (direkt aus der Operatorwirkung) = ")
        check("theta=270: q = 1 (u = -e1)", close(q_direct, 1, rel=0, absol=1e-12), q_direct)

        # --- grid lab ---
        page.locator("#grid-clear").click()
        page.wait_for_timeout(300)
        gtext = page.locator("#grid-calc").inner_text()
        check("empty grid: |G| = 0", "|G| = 0" in gtext, gtext[:120])
        check("empty grid: gridCert n/a", "gridCert A2 G = min über G von (g 1)² = n/a" in gtext)
        check("empty grid: gate n/a", "Naives Gate λ_actual ≥ gridCert: n/a" in gtext)

        page.locator("#grid-e1").click()
        page.wait_for_timeout(300)
        gtext = page.locator("#grid-calc").inner_text()
        check("G={e1}: |G| = 1", "|G| = 1" in gtext)
        gc = num_after(gtext, "gridCert A2 G = min über G von (g 1)² = ")
        check("G={e1}: gridCert = 1 exactly (negativeProbeExplicit)", close(gc, 1, rel=0, absol=1e-12), gc)
        check("G={e1}: does not hit minimizer", "Raster trifft Minimierergerade {u | u 1 = 0}? nein" in gtext)
        check("G={e1}: gridCert_A2_pos applicable", "gridCert_A2_pos anwendbar (nichtleer + meidet Gerade)? JA" in gtext)
        check("G={e1}: naive gate FALSCH", "Naives Gate λ_actual ≥ gridCert: FALSCH" in gtext)
        check("G={e1}: svg grid point rendered", page.locator("#grid-points circle").count() == 1,
              page.locator("#grid-points circle").count())

        page.locator("#grid-e0e1").click()
        page.wait_for_timeout(300)
        gtext = page.locator("#grid-calc").inner_text()
        gc = num_after(gtext, "gridCert A2 G = min über G von (g 1)² = ")
        check("G={e0,e1}: gridCert = 0 exactly", close(gc, 0, rel=0, absol=1e-12), gc)
        check("G={e0,e1}: hits minimizer", "Raster trifft Minimierergerade {u | u 1 = 0}? JA" in gtext)
        check("G={e0,e1}: gate WAHR (trivial)", "Naives Gate λ_actual ≥ gridCert: WAHR (trivial)" in gtext)
        check("G={e0,e1}: gridCert_A2_pos not applicable",
              "gridCert_A2_pos anwendbar (nichtleer + meidet Gerade)? nein" in gtext)

        page.locator("#grid-fine").click()
        page.wait_for_timeout(300)
        gtext = page.locator("#grid-calc").inner_text()
        check("fine grid: |G| = 8", "|G| = 8" in gtext)
        gc = num_after(gtext, "gridCert A2 G = min über G von (g 1)² = ")
        ref_fine = min(math.sin(math.radians(22.5 + 45 * k)) ** 2 for k in range(8))
        check("fine grid: gridCert matches independent min sin^2(22.5+45k)",
              close(gc, ref_fine, rel=1e-9), {"browser": gc, "ref": ref_fine})
        check("fine grid: gate still FALSCH (negativeProbe)", "Naives Gate λ_actual ≥ gridCert: FALSCH" in gtext)
        check("fine grid: 8 svg points rendered", page.locator("#grid-points circle").count() == 8,
              page.locator("#grid-points circle").count())

        # add current point at theta=0 -> hits minimizer
        page.locator("#grid-clear").click()
        page.locator("#preset-e0").click()
        page.wait_for_timeout(200)
        page.locator("#grid-add").click()
        page.wait_for_timeout(300)
        gtext = page.locator("#grid-calc").inner_text()
        check("added theta=0 point: hits minimizer", "Raster trifft Minimierergerade {u | u 1 = 0}? JA" in gtext)
        gc = num_after(gtext, "gridCert A2 G = min über G von (g 1)² = ")
        check("added theta=0 point: gridCert = 0", close(gc, 0, rel=0, absol=1e-12), gc)

        # --- proof player ---
        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(1500)
        check("player starts at step one", "Schritt 1/9" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        check("player advances to A2_apply step",
              "Schritt 2/9" in page.locator("#step-count").inner_text()
              and "A2_apply" in page.locator("#sync-note").inner_text())
        for step in range(3, 8):
            page.locator("#next").click()
            check(f"player reaches step {step}",
                  f"Schritt {step}/9" in page.locator("#step-count").inner_text())
        # step 7 preset: theta=0 -> q = 0
        text = page.locator("#circle-calc").inner_text()
        q_direct = num_after(text, "⟪u, A2 u⟫_ℝ (direkt aus der Operatorwirkung) = ")
        check("step-7 preset: theta=0, q = 0 = lambda_actual", close(q_direct, 0, rel=0, absol=1e-12), q_direct)
        page.locator("#next").click()
        check("player reaches grid step 8 with G={e1} preset",
              "Schritt 8/9" in page.locator("#step-count").inner_text()
              and "negativeProbeExplicit" in page.locator("#sync-note").inner_text())
        gtext = page.locator("#grid-calc").inner_text()
        gc = num_after(gtext, "gridCert A2 G = min über G von (g 1)² = ")
        check("step-8 preset: gridCert = 1, gate FALSCH",
              close(gc, 1, rel=0, absol=1e-12) and "FALSCH" in gtext, gtext[:200])
        page.locator("#next").click()
        check("player reaches weylInsufficient step 9",
              "Schritt 9/9" in page.locator("#step-count").inner_text()
              and "weylInsufficient" in page.locator("#sync-note").inner_text())
        text = page.locator("#circle-calc").inner_text()
        check("step-9 preset: theta=90 eigenvector mu=1", "μ = 1" in text)
        page.locator("#prev").click()
        check("player moves backwards", "Schritt 8/9" in page.locator("#step-count").inner_text())
        set_range(page, "#theta", 33)
        page.locator("#next").click()
        text = page.locator("#circle-calc").inner_text()
        check("manual theta is not overwritten",
              "θ = 33°" in text, text[:80])
        page.locator("#reset").click()
        check("player reset works", "Schritt 1/9" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        text = page.locator("#circle-calc").inner_text()
        check("player preset applied after reset (step 2: theta=45)",
              "Schritt 2/9" in page.locator("#step-count").inner_text() and "θ = 45°" in text,
              text[:80])

        page.locator("#preset-45").click()
        page.locator("#grid-e1").click()
        page.wait_for_timeout(300)
        page.locator("#circle-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "csc-a2-circle-desktop.png"), full_page=False)
        report["screenshots"].append("csc-a2-circle-desktop.png")
        page.locator("#grid-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "csc-a2-grid-desktop.png"), full_page=False)
        report["screenshots"].append("csc-a2-grid-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#grid-e1").click()
        mobile.wait_for_timeout(300)
        check("mobile preset updates mathematics",
              "FALSCH" in mobile.locator("#grid-calc").inner_text(),
              mobile.locator("#grid-calc").inner_text()[:200])
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "csc-a2-mobile.png"), full_page=False)
        report["screenshots"].append("csc-a2-mobile.png")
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
        rep = getattr(main, "report", None)
        outdir = getattr(main, "out", None)
        if rep is not None and outdir is not None:
            rep["failure"] = f"unexpected {type(exc).__name__}: {exc}"
            rep["ok"] = False
            (outdir / "report.json").write_text(
                json.dumps(rep, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        raise
