#!/usr/bin/env python3
"""Browser and independent mathematics checks for the ContinuousSpectralCertificate.A2_apply_e0 page.

Usage: python3 scripts/qa_csc_a2_apply_e0_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently (exact rational literals where the
values are exact; the lab mathematics A2 (x0, x1) = (0, x1) is re-implemented
from the lemma statement A2_apply, not imported from the page JS). Static
checks verify the kernel record, the curation record hashes, the byte-exact
embedded Lean source and the absence of soft hyphens / absolute local paths.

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
NAME = "ContinuousSpectralCertificate.A2_apply_e0"
MODULE = "ContinuousSpectralCertificate"
PAGE_REL = "proofs/csc-a2-apply-e0.html"
SOURCE_REL = "eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean"
SOURCE_SHA = "979416dd77cf1c4282e9e8f204bee74dacb8a1802e7731d2b92d0a5dc4d71d67"
ELAB_TYPE = ("Eq (ContinuousLinearMap.funLike.coe ContinuousSpectralCertificate.A2 (EuclideanSpace.single 0 1))\n"
             "  (instHSMul.hSMul 0 (EuclideanSpace.single 0 1))")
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

    def pair_after(text, marker):
        """Parse '(a, b)' number pair after the marker substring."""
        idx = text.find(marker)
        if idx < 0:
            return None
        m = re.search(r"\((" + NUMBER + r"),\s*(" + NUMBER + r")\)", text[idx + len(marker):])
        return (float(m.group(1)), float(m.group(2))) if m else None

    # ---------- static checks (no browser) ----------
    source_path = ROOT.parent / "beweise-repo" / SOURCE_REL
    source = source_path.read_text(encoding="utf-8")
    check("source sha256 matches queue pin", sha(source_path) == SOURCE_SHA, sha(source_path))

    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/csc_a2_apply_e0.jsonl").read_text(encoding="utf-8").splitlines()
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
    check("proof deps contain A2_apply/A2/single",
          all(dep in record.get("proofDeps", []) for dep in
              ["ContinuousSpectralCertificate.A2_apply", "ContinuousSpectralCertificate.A2",
               "EuclideanSpace.single"]),
          record.get("proofDeps"))

    curation = json.loads((ROOT / "data/proof-atlas/curation/a2_apply_e0-bdedac5ce9.json").read_text(encoding="utf-8"))
    check("curation id and fullName", curation.get("id") == "a2_apply_e0-bdedac5ce9"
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
    check("curation derivationVerified true", curation.get("derivationVerified") is True)
    check("curation publicEvidence still null pre-deployment", curation.get("publicEvidence") is None)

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
    check("review link present", "../data/proof-atlas/review/csc-a2-apply-e0.md" in page_text)
    check("sister page links present", 'href="csc-a2.html"' in page_text
          and 'href="csc-a2-apply.html"' in page_text)
    check("six individually authored steps", page_text.count('<article class="step') == 6,
          page_text.count('<article class="step'))
    snippets = [
        "lemma A2_apply_e0 :",
        "A2 (EuclideanSpace.single 0 (1:ℝ)) = (0:ℝ) • EuclideanSpace.single 0 (1:ℝ) := by",
        "rw [A2_apply]",
        "lemma A2_apply (u : EuclideanSpace ℝ (Fin 2)) :",
        "A2 u = (u 1) • EuclideanSpace.single 1 (1:ℝ) := by",
        "lemma A2_rayleighAssumption : RayleighAssumption A2 0 :=",
        "single_one_ne_zero 0, A2_apply_e0",
        "lemma rayleighMin_A2_eq_zero : rayleighMin A2 = 0 :=",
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
        check("page badge marks eigenvector lemma", "EIGENVEKTOR" in body)
        check("page documents namespace uniqueness", "Namespace" in body and "eindeutig" in body)
        check("page states module comment scope",
              "zertifiziert keine reale Produktionskette" in body)
        check("page states browser values are approximations",
              "Gleitkomma-Approximationen" in body)
        check("page marks lab as consistency display",
              "Konsistenz-Anzeige" in body)

        def lab():
            return page.locator("#lab-calc").inner_text()

        def a2_pair(text):
            return pair_after(text, "A2 u = (0, u 1) = ")

        def check_a2(x0, x1, label):
            """Independent reference from A2_apply: A2 (x0, x1) = (0, x1)."""
            text = lab()
            a2 = a2_pair(text)
            ref = (0.0, x1)
            check(f"{label}: A2 u = (0, x1)",
                  a2 is not None and close(a2[0], ref[0], rel=0, absol=1e-12)
                  and close(a2[1], ref[1], rel=1e-9),
                  {"browser": a2, "ref": ref})
            return text

        # --- default mode e0 (lemma case) ---
        text = lab()
        check("default: mode e0", "Modus: e0" in text)
        check("default: u = e0 = (1,0)", "u = e₀ = (1,0) = (1.000000000000, 0.000000000000)" in text, text[:120])
        check("default: lemma block coordinate (e0 1) = 0",
              "(e₀ 1) = 0.000000000000" in text)
        check("default: lemma block A2 e0 = (e0 1) • e1 = 0",
              "A2 e₀ = (e₀ 1) • e₁ = 0.000000000000 • (0,1) = (0.000000000000, 0.000000000000)" in text)
        check("default: lemma block right side 0 • e0 = 0",
              "Rechte Seite: 0 • e₀ = (0.000000000000, 0.000000000000)" in text)
        check("default: lemma residuum zero",
              "Residuum A2 e₀ − 0·e₀ = (0.000000000000, 0.000000000000)" in text)
        check("default: eigenvector status axis0 lambda 0",
              "u₀-Achse" in text and "Eigenwert 0" in text)
        check("default: A2 arrow hidden (A2 e0 = 0)",
              page.locator("#a2-arrow").evaluate("el=>el.style.display") == "none")
        check("default: u arrow visible with u-dot at (1,0)",
              page.locator("#u-arrow").evaluate("el=>el.style.display") != "none"
              and close(float(page.locator("#u-dot").get_attribute("cx")), 1.0)
              and close(float(page.locator("#u-dot").get_attribute("cy")), 0.0))
        text = check_a2(1.0, 0.0, "default e0")

        # --- mode e1 (contrast: eigenvalue 1) ---
        page.locator("#mode-e1").click()
        page.wait_for_timeout(300)
        text = lab()
        check("mode e1: mode shown", "Modus: e1" in text)
        check("mode e1: u = e1 = (0,1)", "u = e₁ = (0,1) = (0.000000000000, 1.000000000000)" in text)
        check("mode e1: mu block mu=1",
              "μ·u = 1.000000000000 · (0.000000000000, 1.000000000000) = (0.000000000000, 1.000000000000)" in text)
        check("mode e1: residuum A2 u − μ·u zero",
              "Residuum A2 u − μ·u = (0.000000000000, 0.000000000000)" in text)
        check("mode e1: eigenvector status axis1 lambda 1",
              "u₁-Achse" in text and "Eigenwert 1" in text)
        check("mode e1: A2 arrow visible, a2-dot at (0,-1)",
              page.locator("#a2-arrow").evaluate("el=>el.style.display") != "none"
              and close(float(page.locator("#a2-dot").get_attribute("cx")), 0.0)
              and close(float(page.locator("#a2-dot").get_attribute("cy")), -1.0))
        check("mode e1: mu arrow visible",
              page.locator("#mu-arrow").evaluate("el=>el.style.display") != "none")
        text = check_a2(0.0, 1.0, "mode e1")

        # --- free mode: generic default point (1,1) is no eigenvector ---
        page.locator("#mode-free").click()
        page.wait_for_timeout(300)
        check("free mode: controls visible",
              page.locator("#free-controls").evaluate("el=>el.style.display") != "none")
        text = lab()
        check("free mode: mode shown", "Modus: free" in text)
        check("free default (1,1): generic, no eigenvector",
              "generischer Punkt" in text and "kein Eigenvektor" in text)
        check("free default (1,1): mu arrow hidden",
              page.locator("#mu-arrow").evaluate("el=>el.style.display") == "none")
        text = check_a2(1.0, 1.0, "free default (1,1)")

        # --- preset axis0 (1.5, 0): eigenspace lambda 0 ---
        page.locator("#preset-axis0").click()
        page.wait_for_timeout(300)
        text = lab()
        check("preset axis0: sliders set",
              page.locator("#px0").input_value() == "1.5" and page.locator("#px1").input_value() == "0")
        check("preset axis0: u = (1.5, 0)", "(1.500000000000, 0.000000000000)" in text)
        check("preset axis0: eigenspace lambda 0",
              "u₀-Achse" in text and "Eigenwert 0" in text)
        check("preset axis0: mu block mu=0 residuum zero",
              "μ·u = 0.000000000000 · (1.500000000000, 0.000000000000) = (0.000000000000, 0.000000000000)" in text
              and "Residuum A2 u − μ·u = (0.000000000000, 0.000000000000)" in text)
        text = check_a2(1.5, 0.0, "preset axis0 (1.5,0)")
        vb = page.locator("#lab-svg").get_attribute("viewBox").split()
        vx, vy, vw, vh = (float(v) for v in vb)
        ux = float(page.locator("#u-dot").get_attribute("cx"))
        uy = float(page.locator("#u-dot").get_attribute("cy"))
        check("preset axis0: u-Punkt innerhalb des Viewports",
              vx <= ux <= vx + vw and vy <= uy <= vy + vh,
              {"viewBox": vb, "u": (ux, uy)})

        # --- preset axis1 (0, 2): eigenspace lambda 1 ---
        page.locator("#preset-axis1").click()
        page.wait_for_timeout(300)
        text = lab()
        check("preset axis1: u = (0, 2)", "(0.000000000000, 2.000000000000)" in text)
        check("preset axis1: eigenspace lambda 1",
              "u₁-Achse" in text and "Eigenwert 1" in text)
        check("preset axis1: mu block mu=1",
              "μ·u = 1.000000000000 · (0.000000000000, 2.000000000000) = (0.000000000000, 2.000000000000)" in text)
        text = check_a2(0.0, 2.0, "preset axis1 (0,2)")
        ax = float(page.locator("#a2-dot").get_attribute("cx"))
        ay = float(page.locator("#a2-dot").get_attribute("cy"))
        check("preset axis1: A2-Punkt innerhalb des Viewports",
              vx <= ax <= vx + vw and vy <= ay <= vy + vh,
              {"viewBox": vb, "a2": (ax, ay)})

        # --- preset generic (1,1): no eigenvector ---
        page.locator("#preset-generic").click()
        page.wait_for_timeout(300)
        text = lab()
        check("preset generic: kein Eigenvektor", "kein Eigenvektor" in text)
        check("preset generic: mu arrow hidden",
              page.locator("#mu-arrow").evaluate("el=>el.style.display") == "none")
        text = check_a2(1.0, 1.0, "preset generic (1,1)")

        # --- preset neg-e0 (-1, 0): eigenspace lambda 0, negative coordinate ---
        page.locator("#preset-neg-e0").click()
        page.wait_for_timeout(300)
        text = lab()
        check("preset neg-e0: slider not clamped",
              page.locator("#px0").input_value() == "-1", page.locator("#px0").input_value())
        check("preset neg-e0: u = (-1, 0)", "(-1.000000000000, 0.000000000000)" in text)
        check("preset neg-e0: eigenspace lambda 0",
              "u₀-Achse" in text and "Eigenwert 0" in text)
        text = check_a2(-1.0, 0.0, "preset neg-e0 (-1,0)")
        ux = float(page.locator("#u-dot").get_attribute("cx"))
        check("preset neg-e0: u-Punkt innerhalb des Viewports",
              vx <= ux <= vx + vw, {"viewBox": vb, "ux": ux})

        # --- free sliders: generic point (-1.25, 1.75) ---
        set_range(page, "#px0", -1.25)
        set_range(page, "#px1", 1.75)
        page.wait_for_timeout(300)
        text = lab()
        check("free sliders: u = (-1.25, 1.75)",
              "(-1.250000000000, 1.750000000000)" in text, text[:120])
        check("free sliders: generic, no eigenvector", "kein Eigenvektor" in text)
        text = check_a2(-1.25, 1.75, "free sliders (-1.25,1.75)")

        # --- edge case u = 0 ---
        set_range(page, "#px0", 0)
        set_range(page, "#px1", 0)
        page.wait_for_timeout(300)
        text = lab()
        check("zero: u = 0 status text", "u = 0: 0 = μ·0 für jedes μ" in text)
        check("zero: u arrow hidden (null vector)",
              page.locator("#u-arrow").evaluate("el=>el.style.display") == "none")
        check("zero: A2 u = (0,0)", "A2 u = (0, u 1) = (0.000000000000, 0.000000000000)" in text)

        # --- exact rational example from the page table: (3/5, 4/5) ---
        set_range(page, "#px0", 0.6)
        set_range(page, "#px1", 0.8)
        page.wait_for_timeout(300)
        text = lab()
        a2 = a2_pair(text)
        check("rational example (3/5,4/5): A2 u = (0, 4/5) exactly",
              a2 is not None and close(a2[0], Fr(0), rel=0, absol=1e-12)
              and close(a2[1], Fr(4, 5), rel=1e-9),
              {"browser": a2, "exact": "(0, 4/5)"})
        check("rational example (3/5,4/5): generic, no eigenvector", "kein Eigenvektor" in text)

        # --- proof player ---
        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(1500)
        check("player starts at step one", "Schritt 1/6" in page.locator("#step-count").inner_text())
        check("step 1: sync note names the lemma statement",
              "Schritt 1" in page.locator("#sync-note").inner_text())
        check("step 1: lab in e0 mode", "Modus: e0" in lab())
        page.locator("#next").click()
        check("player advances to step 2 (rw [A2_apply])",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and "rw [A2_apply]" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player reaches step 3 (coordinate (e0 1) = 0)",
              "Schritt 3/6" in page.locator("#step-count").inner_text()
              and "(e₀ 1) = 0" in page.locator("#sync-note").inner_text())
        check("step 3: lab still e0 mode", "Modus: e0" in lab())
        page.locator("#next").click()
        check("player reaches step 4 (simp schliesst)",
              "Schritt 4/6" in page.locator("#step-count").inner_text()
              and "simp" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player reaches step 5 with e1 contrast preset",
              "Schritt 5/6" in page.locator("#step-count").inner_text()
              and "Modus: e1" in lab())
        page.locator("#next").click()
        check("player reaches step 6 with free preset (1,0)",
              "Schritt 6/6" in page.locator("#step-count").inner_text()
              and "Modus: free" in lab()
              and "(1.000000000000, 0.000000000000)" in lab())
        check("step 6: sync note names usage",
              "A2_rayleighAssumption" in page.locator("#sync-note").inner_text())
        page.locator("#prev").click()
        check("player moves backwards", "Schritt 5/6" in page.locator("#step-count").inner_text())
        # manual parameter protection: at step 6 (free mode) change x0 manually,
        # then navigate away and back — the player preset must not overwrite it
        page.locator("#next").click()
        set_range(page, "#px0", 1.1)
        page.wait_for_timeout(200)
        page.locator("#prev").click()
        page.locator("#next").click()
        text = lab()
        check("manual x0 is not overwritten by player preset",
              "(1.100000000000, 0.000000000000)" in text, text[:120])
        check("manual note shown", "Manuelle Parameter" in page.locator("#sync-note").inner_text())
        page.locator("#reset").click()
        check("player reset works", "Schritt 1/6" in page.locator("#step-count").inner_text())
        check("reset restores e0 preset", "Modus: e0" in lab())
        # step slider jumps to an arbitrary step
        set_range(page, "#step-slider", 3)
        page.wait_for_timeout(200)
        check("step slider jumps to step 4", "Schritt 4/6" in page.locator("#step-count").inner_text())
        # keyboard control
        page.locator("#proof-player").focus()
        page.keyboard.press("ArrowRight")
        check("keyboard ArrowRight advances", "Schritt 5/6" in page.locator("#step-count").inner_text())
        page.keyboard.press("ArrowLeft")
        check("keyboard ArrowLeft goes back", "Schritt 4/6" in page.locator("#step-count").inner_text())

        page.locator("#mode-e0").click()
        page.wait_for_timeout(300)
        page.locator("#lab-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "csc-a2-apply-e0-lab-e0-desktop.png"), full_page=False)
        report["screenshots"].append("csc-a2-apply-e0-lab-e0-desktop.png")
        page.locator("#mode-free").click()
        page.locator("#preset-generic").click()
        page.wait_for_timeout(300)
        page.locator("#lab-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "csc-a2-apply-e0-lab-generic-desktop.png"), full_page=False)
        report["screenshots"].append("csc-a2-apply-e0-lab-generic-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#mode-e1").click()
        mobile.wait_for_timeout(300)
        check("mobile mode switch updates mathematics",
              "Modus: e1" in mobile.locator("#lab-calc").inner_text(),
              mobile.locator("#lab-calc").inner_text()[:120])
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "csc-a2-apply-e0-mobile.png"), full_page=False)
        report["screenshots"].append("csc-a2-apply-e0-mobile.png")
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
