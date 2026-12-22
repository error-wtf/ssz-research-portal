#!/usr/bin/env python3
"""Browser and independent mathematics checks for the ContinuousSpectralCertificate.A2_rayleighAssumption page.

Usage: python3 scripts/qa_csc_a2_rayleighassumption_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently (exact rational literals where the
values are exact; the lab mathematics — A2 u = (0, u 1) via A2_apply and
⟪u, A2 u⟫ = (u 1)^2 via quadForm_A2, lower bound 0*‖u‖² = 0, Rayleigh
quotient Q(u) = (u 1)^2/‖u‖² for u ≠ 0 — is re-implemented from the lemma
statements, not imported from the page JS). Static checks verify the kernel
record, the curation record hashes, the byte-exact embedded Lean source and
the absence of soft hyphens / absolute local paths.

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
NAME = "ContinuousSpectralCertificate.A2_rayleighAssumption"
MODULE = "ContinuousSpectralCertificate"
PAGE_REL = "proofs/csc-a2-rayleighassumption.html"
SOURCE_REL = "eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean"
SOURCE_SHA = "979416dd77cf1c4282e9e8f204bee74dacb8a1802e7731d2b92d0a5dc4d71d67"
ELAB_TYPE = "ContinuousSpectralCertificate.RayleighAssumption ContinuousSpectralCertificate.A2 0"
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

    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/csc_a2_rayleighassumption.jsonl").read_text(encoding="utf-8").splitlines()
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
    check("proof deps contain RayleighAssumption.mk/single_one_ne_zero/A2_apply_e0/quadForm_A2/sq_nonneg",
          all(dep in record.get("proofDeps", []) for dep in
              ["ContinuousSpectralCertificate.RayleighAssumption.mk",
               "ContinuousSpectralCertificate.single_one_ne_zero",
               "ContinuousSpectralCertificate.A2_apply_e0",
               "ContinuousSpectralCertificate.quadForm_A2",
               "sq_nonneg"]),
          record.get("proofDeps"))

    curation = json.loads((ROOT / "data/proof-atlas/curation/a2_rayleighassumption-93331040ad.json").read_text(encoding="utf-8"))
    check("curation id and fullName", curation.get("id") == "a2_rayleighassumption-93331040ad"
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
    check("curation probe coverage wording precise (17 ausgewählte, nicht 'des Moduls')",
          "17 ausgewählte Deklarationen" in json.dumps(curation, ensure_ascii=False)
          and "17/17 Deklarationen des Moduls" not in json.dumps(curation, ensure_ascii=False))

    page_text = (ROOT / PAGE_REL).read_text(encoding="utf-8")
    check("no soft hyphens in page", "\u00ad" not in page_text)
    # Suchmuster als Regex mit Zeichenklasse: matcht absolute Home-Pfade im
    # Zieltext, ohne dass das Literal selbst im Skript steht (Scanner-Sauberkeit).
    check("no absolute local paths in page", not re.search(r"/[h]ome/", page_text))
    check("no cyrillic characters in page",
          not any(0x400 <= ord(ch) <= 0x4FF for ch in page_text))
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
    check("review link present", "../data/proof-atlas/review/csc-a2-rayleighassumption.md" in page_text)
    check("sister page links present", 'href="csc-a2.html"' in page_text
          and 'href="csc-a2-apply.html"' in page_text
          and 'href="csc-a2-apply-e0.html"' in page_text)
    check("six individually authored steps", page_text.count('<article class="step') == 6,
          page_text.count('<article class="step'))
    snippets = [
        "lemma A2_rayleighAssumption : RayleighAssumption A2 0 :=",
        "structure RayleighAssumption (A : E →L[ℝ] E) (μ : ℝ) : Prop where",
        "eigvec : ∃ v : E, v ≠ 0 ∧ A v = μ • v",
        "lower : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ",
        "lemma single_one_ne_zero (i : Fin 2) :",
        "lemma A2_apply_e0 :",
        "lemma quadForm_A2 (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, A2 u⟫_ℝ = (u 1) ^ 2 := by",
        "theorem rayleighMin_eq_of_rayleighAssumption (A : E →L[ℝ] E) {μ : ℝ}",
        "lemma rayleighMin_A2_eq_zero : rayleighMin A2 = 0 :=",
        "simpa using sq_nonneg (u 1)",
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
        check("page badge marks proved Rayleigh instance", "RAYLEIGH-ANNAHME BEWIESEN" in body)
        check("page documents namespace uniqueness", "Namespace" in body and "eindeutig" in body)
        check("page states module comment scope",
              "zertifiziert keine reale Produktionskette" in body)
        check("page states browser values are approximations",
              "Gleitkomma-Approximationen" in body)
        check("page marks lab as consistency display",
              "Konsistenz-Anzeige" in body)

        def lab():
            return page.locator("#lab-calc").inner_text()

        def check_lab(x0, x1, label, expect_eq):
            """Independent reference from the lemma statements:
            A2 u = (0, x1) (A2_apply); ⟪u, A2 u⟫ = x1^2 (quadForm_A2);
            lower = 0*‖u‖² = 0; residuum = x1^2; Q = x1^2/(x0^2+x1^2) for u ≠ 0."""
            text = lab()
            norm2 = num_after(text, "‖u‖² = ")
            a2 = pair_after(text, "A2 u = (0, u 1) = ")
            qf = num_after(text, "Quadratische Form: ⟪u, A2 u⟫_ℝ = (u 1)² = ")
            resid = num_after(text, "Residuum ⟪u, A2 u⟫ − μ·‖u‖² = ")
            ref_norm2 = x0 * x0 + x1 * x1
            ref_qf = x1 * x1
            check(f"{label}: ‖u‖² = x0²+x1²", close(norm2, ref_norm2, rel=1e-9),
                  {"browser": norm2, "ref": ref_norm2})
            check(f"{label}: A2 u = (0, x1)",
                  a2 is not None and close(a2[0], 0.0, rel=0, absol=1e-12)
                  and close(a2[1], x1, rel=1e-9),
                  {"browser": a2, "ref": (0.0, x1)})
            check(f"{label}: quadratische Form = x1²",
                  close(qf, ref_qf, rel=1e-9), {"browser": qf, "ref": ref_qf})
            check(f"{label}: Residuum = x1² − 0 ≥ 0",
                  close(resid, ref_qf, rel=1e-9) and resid >= -1e-12,
                  {"browser": resid, "ref": ref_qf})
            eq_text = "Gleichheitsfall (u 1 = 0): JA" in text
            check(f"{label}: Gleichheitsfall {'JA' if expect_eq else 'NEIN'}",
                  eq_text == expect_eq, text[text.find("Gleichheitsfall"):text.find("Gleichheitsfall") + 60])
            if ref_norm2 < 1e-12:
                check(f"{label}: Q(u) n/a für u = 0",
                      "n/a (u = 0" in text)
            else:
                q = num_after(text, "Rayleigh-Quotient Q(u) = ⟪u, A2 u⟫ / ‖u‖² = ")
                check(f"{label}: Q(u) = x1²/‖u‖²",
                      close(q, ref_qf / ref_norm2, rel=1e-9),
                      {"browser": q, "ref": ref_qf / ref_norm2})
            return text

        # --- default mode e0 (eigvec witness, preset of player step 1) ---
        text = lab()
        check("default: mode e0", "Modus: e0" in text)
        check("default: u = e₀ = (1,0)", "u = e₀ = (1,0) = (1.000000000000, 0.000000000000)" in text, text[:120])
        check("default: eigvec-Beleg line present",
              "eigvec-Beleg (Festwert des Lemmas): v = e₀ = (1,0)" in text
              and "single_one_ne_zero 0" in text and "A2_apply_e0" in text)
        check("default: A2 arrow hidden (A2 e0 = 0)",
              page.locator("#a2-arrow").evaluate("el=>el.style.display") == "none")
        check("default: u arrow visible with u-dot at (1,0)",
              page.locator("#u-arrow").evaluate("el=>el.style.display") != "none"
              and close(float(page.locator("#u-dot").get_attribute("cx")), 1.0)
              and close(float(page.locator("#u-dot").get_attribute("cy")), 0.0))
        check_lab(1.0, 0.0, "default e0", expect_eq=True)

        # --- free mode default point (1,1) ---
        page.locator("#mode-free").click()
        page.wait_for_timeout(300)
        check("free mode: controls visible",
              page.locator("#free-controls").evaluate("el=>el.style.display") != "none")
        text = lab()
        check("free mode: mode shown", "Modus: free" in text)
        check_lab(1.0, 1.0, "free default (1,1)", expect_eq=False)

        # --- preset standard (0.6, 0.8): unit vector, Q = 16/25 ---
        page.locator("#preset-standard").click()
        page.wait_for_timeout(300)
        text = check_lab(0.6, 0.8, "preset standard (0.6,0.8)", expect_eq=False)
        qf = num_after(text, "Quadratische Form: ⟪u, A2 u⟫_ℝ = (u 1)² = ")
        check("preset standard: ⟪u, A2 u⟫ = 16/25 exactly",
              close(qf, Fr(16, 25), rel=1e-9), {"browser": qf, "exact": "16/25"})
        q = num_after(text, "Rayleigh-Quotient Q(u) = ⟪u, A2 u⟫ / ‖u‖² = ")
        check("preset standard: Q = 16/25 (‖u‖ = 1)",
              close(q, Fr(16, 25), rel=1e-9), {"browser": q, "exact": "16/25"})

        # --- preset axis0 (1.5, 0): equality case on the kernel axis ---
        page.locator("#preset-axis0").click()
        page.wait_for_timeout(300)
        text = check_lab(1.5, 0.0, "preset axis0 (1.5,0)", expect_eq=True)
        check("preset axis0: sliders set",
              page.locator("#px0").input_value() == "1.5" and page.locator("#px1").input_value() == "0")
        vb = page.locator("#lab-svg").get_attribute("viewBox").split()
        vx, vy, vw, vh = (float(v) for v in vb)
        ux = float(page.locator("#u-dot").get_attribute("cx"))
        uy = float(page.locator("#u-dot").get_attribute("cy"))
        check("preset axis0: u-Punkt innerhalb des Viewports",
              vx <= ux <= vx + vw and vy <= uy <= vy + vh,
              {"viewBox": vb, "u": (ux, uy)})

        # --- preset generic (1,1): no equality, Q = 1/2 ---
        page.locator("#preset-generic").click()
        page.wait_for_timeout(300)
        text = check_lab(1.0, 1.0, "preset generic (1,1)", expect_eq=False)
        q = num_after(text, "Rayleigh-Quotient Q(u) = ⟪u, A2 u⟫ / ‖u‖² = ")
        check("preset generic: Q = 1/2 exactly", close(q, Fr(1, 2), rel=1e-9),
              {"browser": q, "exact": "1/2"})

        # --- preset zero (0,0): edge case u = 0 ---
        page.locator("#preset-zero").click()
        page.wait_for_timeout(300)
        text = check_lab(0.0, 0.0, "preset zero (0,0)", expect_eq=True)
        check("preset zero: u arrow hidden (null vector)",
              page.locator("#u-arrow").evaluate("el=>el.style.display") == "none")

        # --- free sliders: generic point (-1.25, 1.75) ---
        set_range(page, "#px0", -1.25)
        set_range(page, "#px1", 1.75)
        page.wait_for_timeout(300)
        text = lab()
        check("free sliders: u = (-1.25, 1.75)",
              "(-1.250000000000, 1.750000000000)" in text, text[:120])
        check_lab(-1.25, 1.75, "free sliders (-1.25,1.75)", expect_eq=False)

        # --- exact rational example from the page table: (3/5, 4/5) ---
        set_range(page, "#px0", 0.6)
        set_range(page, "#px1", 0.8)
        page.wait_for_timeout(300)
        text = lab()
        qf = num_after(text, "Quadratische Form: ⟪u, A2 u⟫_ℝ = (u 1)² = ")
        check("rational example (3/5,4/5): ⟪u, A2 u⟫ = 16/25 exactly",
              close(qf, Fr(16, 25), rel=1e-9), {"browser": qf, "exact": "16/25"})

        # --- proof player ---
        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(1500)
        check("player starts at step one", "Schritt 1/6" in page.locator("#step-count").inner_text())
        check("step 1: sync note names the structure",
              "Schritt 1" in page.locator("#sync-note").inner_text()
              and "eigvec" in page.locator("#sync-note").inner_text())
        check("step 1: lab in e0 mode (preset)", "Modus: e0" in lab())
        page.locator("#next").click()
        check("player advances to step 2 (eigvec tripel)",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and "eigvec" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player reaches step 3 (single_one_ne_zero)",
              "Schritt 3/6" in page.locator("#step-count").inner_text()
              and "single_one_ne_zero" in page.locator("#sync-note").inner_text())
        check("step 3: lab still e0 mode", "Modus: e0" in lab())
        page.locator("#next").click()
        check("player reaches step 4 (A2_apply_e0)",
              "Schritt 4/6" in page.locator("#step-count").inner_text()
              and "A2_apply_e0" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player reaches step 5 with free preset (1,1)",
              "Schritt 5/6" in page.locator("#step-count").inner_text()
              and "Modus: free" in lab()
              and "sq_nonneg" in page.locator("#sync-note").inner_text())
        text = lab()
        check("step 5: generic point residuum 1",
              "Residuum ⟪u, A2 u⟫ − μ·‖u‖² = 1.000000000000" in text, text[:200])
        page.locator("#next").click()
        check("player reaches step 6 with free preset (1,0) — equality case",
              "Schritt 6/6" in page.locator("#step-count").inner_text()
              and "Modus: free" in lab()
              and "Gleichheitsfall (u 1 = 0): JA" in lab())
        check("step 6: sync note names the bridge",
              "rayleighMin_eq_of_rayleighAssumption" in page.locator("#sync-note").inner_text())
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
        page.screenshot(path=str(out / "csc-a2-rayleighassumption-lab-e0-desktop.png"), full_page=False)
        report["screenshots"].append("csc-a2-rayleighassumption-lab-e0-desktop.png")
        page.locator("#mode-free").click()
        page.locator("#preset-generic").click()
        page.wait_for_timeout(300)
        page.locator("#lab-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "csc-a2-rayleighassumption-lab-generic-desktop.png"), full_page=False)
        report["screenshots"].append("csc-a2-rayleighassumption-lab-generic-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#mode-free").click()
        mobile.locator("#preset-axis0").click()
        mobile.wait_for_timeout(300)
        check("mobile preset updates mathematics",
              "Gleichheitsfall (u 1 = 0): JA" in mobile.locator("#lab-calc").inner_text(),
              mobile.locator("#lab-calc").inner_text()[:200])
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "csc-a2-rayleighassumption-mobile.png"), full_page=False)
        report["screenshots"].append("csc-a2-rayleighassumption-mobile.png")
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
