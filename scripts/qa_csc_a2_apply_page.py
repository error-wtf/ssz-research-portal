#!/usr/bin/env python3
"""Browser and independent mathematics checks for the ContinuousSpectralCertificate.A2_apply page.

Usage: python3 scripts/qa_csc_a2_apply_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently (exact rational literals where the
values are exact: presets e0/e1/zero/neg/axis and the default point; the
three lab routes are re-implemented from the lemma statement, not imported
from the page JS). Static checks verify the kernel record, the curation
record hashes, the byte-exact embedded Lean source and the absence of soft
hyphens / absolute local paths.

Kernel-kind note: Lean elaborates `lemma` as thmInfo, so the kernel export
reports kind='theorem' while the queue kind is 'lemma' (source parsing).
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
NAME = "ContinuousSpectralCertificate.A2_apply"
MODULE = "ContinuousSpectralCertificate"
PAGE_REL = "proofs/csc-a2-apply.html"
SOURCE_REL = "eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean"
SOURCE_SHA = "979416dd77cf1c4282e9e8f204bee74dacb8a1802e7731d2b92d0a5dc4d71d67"
ELAB_TYPE = ("∀ (u : EuclideanSpace Real (Fin 2)),\n"
             "  Eq (ContinuousLinearMap.funLike.coe ContinuousSpectralCertificate.A2 u)\n"
             "    (instHSMul.hSMul (u.ofLp 1) (EuclideanSpace.single 1 1))")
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

    def num_after(text, marker):
        """First NUMBER token after the marker substring."""
        idx = text.find(marker)
        if idx < 0:
            return None
        m = re.search(NUMBER, text[idx + len(marker):])
        return float(m.group(0)) if m else None

    def pair_after(text, marker):
        """Parse '(a, b)' number pair after the marker."""
        idx = text.find(marker)
        if idx < 0:
            return None
        m = re.search(r"\((" + NUMBER + r"),\s*(" + NUMBER + r")\)", text[idx + len(marker):])
        return (float(m.group(1)), float(m.group(2))) if m else None

    # ---------- static checks (no browser) ----------
    source_path = ROOT.parent / "beweise-repo" / SOURCE_REL
    source = source_path.read_text(encoding="utf-8")
    check("source sha256 matches queue pin", sha(source_path) == SOURCE_SHA, sha(source_path))

    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/csc_a2_apply.jsonl").read_text(encoding="utf-8").splitlines()
    records = [json.loads(line) for line in kernel_lines if line.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module", record.get("module") == MODULE, record.get("module"))
    check("kernel kind is theorem (lemma elaborates as thmInfo)",
          record.get("kind") == "theorem", record.get("kind"))
    check("exact elaborated type", record.get("elaboratedType") == ELAB_TYPE,
          record.get("elaboratedType"))
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
          record.get("axioms"))
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("proof deps contain A2/proj/proj_apply/single",
          all(dep in record.get("proofDeps", []) for dep in
              ["ContinuousSpectralCertificate.A2", "EuclideanSpace.proj",
               "PiLp.proj_apply", "EuclideanSpace.single"]),
          record.get("proofDeps"))

    curation = json.loads((ROOT / "data/proof-atlas/curation/a2_apply-428480261e.json").read_text(encoding="utf-8"))
    check("curation id and fullName", curation.get("id") == "a2_apply-428480261e"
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
          isinstance(curation.get("derivation"), list) and len(curation["derivation"]) >= 6
          and all(isinstance(s, str) and s.strip() for s in curation["derivation"]))
    check("curation explanation present", isinstance(curation.get("explanation"), str)
          and len(curation["explanation"]) > 500)
    check("curation kernelKindNote present (ehrliche theorem/lemma-Annotation)",
          isinstance(curation["kernelEvidence"].get("kernelKindNote"), str)
          and "thmInfo" in curation["kernelEvidence"]["kernelKindNote"])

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
                   'id="lab-panel"', 'id="proof-player"', 'id="lean-proof"',
                   'id="review-status"', 'id="lab-svg"', 'id="lab-calc"', 'id="sync-note"']:
        check("anchor present: " + anchor, anchor in page_text)
    check("review link present", "../data/proof-atlas/review/csc-a2-apply.md" in page_text)
    check("sister page link present", 'href="csc-a2.html"' in page_text)
    check("six individually authored steps", page_text.count('<article class="step') == 6,
          page_text.count('<article class="step'))
    snippets = [
        "lemma A2_apply (u : EuclideanSpace ℝ (Fin 2)) :",
        "A2 u = (u 1) • EuclideanSpace.single 1 (1:ℝ) := by",
        "simp [A2, ContinuousLinearMap.smulRight_apply]",
        "noncomputable def A2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=",
        "lemma quadForm_A2 (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, A2 u⟫_ℝ = (u 1) ^ 2 := by",
        "rw [A2_apply, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul,",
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
        check("six steps render", page.locator(".step").count() == 6, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page shows kernel kind annotation", "thmInfo" in body)
        check("page badge marks pointwise operator formula", "PUNKTWEISE OPERATORFORMEL" in body)
        check("page documents namespace uniqueness", "Namespace" in body and "eindeutig" in body)
        check("page states module comment scope",
              "zertifiziert keine reale Produktionskette" in body)
        check("page states browser values are approximations",
              "Gleitkomma-Approximationen" in body)
        check("page marks matrix route as consistency display",
              "Konsistenz-Anzeige" in body and "kein" in body)

        def lab_routes(text):
            """Parse the three routes and residua from the lab output."""
            s = num_after(text, "s = (proj 1) u = u 1 = ")
            a_def = pair_after(text, "A2 u = s • e1 = ")
            a_lemma = pair_after(text, "A2 u = (u 1) • single 1 1 ---\nA2 u = ")
            if a_lemma is None:
                # fallback: second 'A2 u = (' occurrence after the lemma header
                idx = text.find("Lemma-Route")
                a_lemma = pair_after(text[idx:], "A2 u = ") if idx >= 0 else None
            a_mat = pair_after(text, "A2 u = (0·x0 + 0·x1, 0·x0 + 1·x1) = ")
            res_ab = pair_after(text, "Residuum (a) − (b) = ")
            res_ac = pair_after(text, "Residuum (a) − (c) = ")
            return s, a_def, a_lemma, a_mat, res_ab, res_ac

        def check_routes(x0, x1, label):
            text = page.locator("#lab-calc").inner_text()
            s, a_def, a_lemma, a_mat, res_ab, res_ac = lab_routes(text)
            # independent references from the lemma statement
            ref_s = x1
            ref_def = (0.0, x1)          # s • e1 = (0, x1)
            ref_lemma = (x1 * 0, x1 * 1)  # (u 1) • (0,1)
            ref_mat = (0 * x0 + 0 * x1, 0 * x0 + 1 * x1)
            check(f"{label}: s = x1", close(s, ref_s, rel=1e-9), {"browser": s, "ref": ref_s})
            check(f"{label}: definitionsroute = (0, x1)",
                  a_def is not None and close(a_def[0], ref_def[0], rel=0, absol=1e-12)
                  and close(a_def[1], ref_def[1], rel=1e-9),
                  {"browser": a_def, "ref": ref_def})
            check(f"{label}: lemma-route = (u 1) • e1",
                  a_lemma is not None and close(a_lemma[0], ref_lemma[0], rel=0, absol=1e-12)
                  and close(a_lemma[1], ref_lemma[1], rel=1e-9),
                  {"browser": a_lemma, "ref": ref_lemma})
            check(f"{label}: matrix-route = diag(0,1) u",
                  a_mat is not None and close(a_mat[0], ref_mat[0], rel=0, absol=1e-12)
                  and close(a_mat[1], ref_mat[1], rel=1e-9),
                  {"browser": a_mat, "ref": ref_mat})
            check(f"{label}: residuum (a)-(b) numerically zero",
                  res_ab is not None and abs(res_ab[0]) < 1e-9 and abs(res_ab[1]) < 1e-9, res_ab)
            check(f"{label}: residuum (a)-(c) numerically zero",
                  res_ac is not None and abs(res_ac[0]) < 1e-9 and abs(res_ac[1]) < 1e-9, res_ac)
            return text

        # --- default point (0.6, 0.8) ---
        text = check_routes(0.6, 0.8, "default (0.6, 0.8)")
        check("default: no kernel-line note", "Kern-Geraden {u | u 1 = 0}? nein" in text)
        check("default: no norm condition note", "Normbedingung noetig? nein" in text)

        # --- preset e0 = (1, 0): A2 u = 0, kernel line ---
        page.locator("#preset-e0").click()
        page.wait_for_timeout(300)
        text = check_routes(1.0, 0.0, "preset e0 (1,0)")
        check("preset e0: on kernel line", "Kern-Geraden {u | u 1 = 0}? JA" in text)
        check("preset e0: A2 u = 0 shown", "A2 u = s • e1 = (0.000000000000, 0.000000000000)" in text)

        # --- preset e1 = (0, 1): A2 u = e1 ---
        page.locator("#preset-e1").click()
        page.wait_for_timeout(300)
        text = check_routes(0.0, 1.0, "preset e1 (0,1)")
        check("preset e1: A2 u = (0,1) = e1", "A2 u = s • e1 = (0.000000000000, 1.000000000000)" in text)

        # --- preset zero: u = 0 edge case ---
        page.locator("#preset-zero").click()
        page.wait_for_timeout(300)
        text = check_routes(0.0, 0.0, "preset zero (0,0)")
        check("preset zero: on kernel line (u=0)", "Kern-Geraden {u | u 1 = 0}? JA" in text)
        check("preset zero: u-arrow hidden (null vector)",
              page.locator("#u-arrow").evaluate("el=>el.style.display") == "none")

        # --- preset neg (2, -3): negative coordinate ---
        page.locator("#preset-neg").click()
        page.wait_for_timeout(300)
        text = check_routes(2.0, -3.0, "preset neg (2,-3)")
        check("preset neg: A2 u = (0,-3)", "A2 u = s • e1 = (0.000000000000, -3.000000000000)" in text)
        # Review-Befund: Preset muss innerhalb der UI-Grenzen liegen (Slider ±3,
        # viewBox ±3.5) — u-Punkt und A2-Punkt muessen im sichtbaren Viewport sein.
        vb = page.locator("#lab-svg").get_attribute("viewBox").split()
        vx, vy, vw, vh = (float(v) for v in vb)
        ux = float(page.locator("#u-dot").get_attribute("cx"))
        uy = float(page.locator("#u-dot").get_attribute("cy"))
        check("preset neg: u-Punkt innerhalb des Viewports",
              vx <= ux <= vx + vw and vy <= uy <= vy + vh,
              {"viewBox": vb, "u": (ux, uy)})
        check("preset neg: Slider-Wert nicht geclampt",
              page.locator("#px1").input_value() == "-3",
              page.locator("#px1").input_value())

        # --- preset axis (1.5, 0): kernel line with x0 != 0 ---
        page.locator("#preset-axis").click()
        page.wait_for_timeout(300)
        text = check_routes(1.5, 0.0, "preset axis (1.5,0)")
        check("preset axis: on kernel line", "Kern-Geraden {u | u 1 = 0}? JA" in text)

        # --- free sliders: non-unit point (-1.25, 1.75) ---
        set_range(page, "#px0", -1.25)
        set_range(page, "#px1", 1.75)
        page.wait_for_timeout(300)
        text = check_routes(-1.25, 1.75, "free sliders (-1.25, 1.75)")
        check("free sliders: u line shows coordinates", "u = (x0, x1) = (-1.250000000000, 1.750000000000)" in text)

        # --- exact rational example from the page table: (3/5, 4/5) ---
        set_range(page, "#px0", 0.6)
        set_range(page, "#px1", 0.8)
        page.wait_for_timeout(300)
        text = page.locator("#lab-calc").inner_text()
        _s, a_def, _a_lemma, _a_mat, _res_ab, _res_ac = lab_routes(text)
        check("rational example (3/5,4/5): A2 u = (0, 4/5) exactly",
              a_def is not None and close(a_def[0], Fr(0), rel=0, absol=1e-12)
              and close(a_def[1], Fr(4, 5), rel=1e-9),
              {"browser": a_def, "exact": "(0, 4/5)"})

        # --- proof player ---
        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(1500)
        check("player starts at step one", "Schritt 1/6" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        check("player advances to definition step",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and "entf" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player reaches smulRight_apply step",
              "Schritt 3/6" in page.locator("#step-count").inner_text()
              and "smulRight_apply" in page.locator("#sync-note").inner_text())
        text = page.locator("#lab-calc").inner_text()
        check("step-3 preset applied (-0.7, 1.4)", "u = (x0, x1) = (-0.700000000000, 1.400000000000)" in text,
              text[:80])
        page.locator("#next").click()
        check("player reaches projection step",
              "Schritt 4/6" in page.locator("#step-count").inner_text()
              and "proj" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player reaches result step with zero preset",
              "Schritt 5/6" in page.locator("#step-count").inner_text()
              and "u = 0" in page.locator("#sync-note").inner_text())
        text = page.locator("#lab-calc").inner_text()
        check("step-5 preset: u = (0,0)", "u = (x0, x1) = (0.000000000000, 0.000000000000)" in text)
        page.locator("#next").click()
        check("player reaches usage/scope step 6",
              "Schritt 6/6" in page.locator("#step-count").inner_text()
              and "quadForm_A2" in page.locator("#sync-note").inner_text())
        page.locator("#prev").click()
        check("player moves backwards", "Schritt 5/6" in page.locator("#step-count").inner_text())
        set_range(page, "#px0", 1.1)
        page.locator("#next").click()
        text = page.locator("#lab-calc").inner_text()
        check("manual x0 is not overwritten", "u = (x0, x1) = (1.100000000000, 0.000000000000)" in text,
              text[:80])
        page.locator("#reset").click()
        check("player reset works", "Schritt 1/6" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        text = page.locator("#lab-calc").inner_text()
        check("player preset applied after reset (step 2: 0.6/0.8)",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and "u = (x0, x1) = (0.600000000000, 0.800000000000)" in text, text[:80])

        page.locator("#preset-standard").click()
        page.wait_for_timeout(300)
        page.locator("#lab-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "csc-a2-apply-lab-desktop.png"), full_page=False)
        report["screenshots"].append("csc-a2-apply-lab-desktop.png")
        page.locator("#preset-neg").click()
        page.wait_for_timeout(300)
        page.locator("#lab-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "csc-a2-apply-neg-desktop.png"), full_page=False)
        report["screenshots"].append("csc-a2-apply-neg-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#preset-zero").click()
        mobile.wait_for_timeout(300)
        check("mobile preset updates mathematics",
              "u = (x0, x1) = (0.000000000000, 0.000000000000)" in mobile.locator("#lab-calc").inner_text(),
              mobile.locator("#lab-calc").inner_text()[:120])
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "csc-a2-apply-mobile.png"), full_page=False)
        report["screenshots"].append("csc-a2-apply-mobile.png")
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
