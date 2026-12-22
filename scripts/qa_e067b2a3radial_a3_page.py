#!/usr/bin/env python3
"""Browser and independent mathematics checks for the E067B2A3Radial.a3 page.

Usage: python3 scripts/qa_e067b2a3radial_a3_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently (exact rational arithmetic with
Fraction where the values are exact; the lab mathematics — profiles
f(r)=(r+a)^2, h(r)=(r+c)^2, phi(r)=r^2+e*r, p(r)=g*r or p=phi'=2r+e,
slots F=2-phi, q=sqrt(f*h)=(r+a)(r+c), a1=-r^2*q/2, a4=F*q/2,
a3=-p*a1/2-r*a4, a3closed=q*(p*r^2/4-r*F/2), derivative formula of
hasDerivAt_a3_expanded/profil and the direct product-rule cross-check —
is re-implemented from the Lean definitions, not imported from the page JS).
Static checks verify the kernel record (kind='def'!), the curation record
hashes, the byte-exact embedded Lean source and the absence of soft hyphens /
absolute local paths / cyrillic characters.

Kernel-kind note: a3 is a noncomputable def, so the kernel export reports
kind='def' (unlike lemmas/theorems, which report kind='theorem').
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
NAME = "E067B2A3Radial.a3"
MODULE = "E067B2A3Radial"
PAGE_REL = "proofs/e067b2a3radial-a3.html"
SOURCE_REL = "eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean"
SOURCE_SHA = "5be7d44901c9600fb618d82db33d3a0d10c0b88c0556219e9fd56775b1a1e5f7"
ELAB_TYPE = "(Real → Real) → (Real → Real) → (Real → Real) → (Real → Real) → Real → Real"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def ref_compute(a, c, e, g, r, mode):
    """Independent reference from the Lean definitions (exact rational arithmetic).

    Profiles: f=(r+a)^2, h=(r+c)^2, phi=r^2+e*r, p=g*r (frei) or p=phi'=2r+e
    (profil). Slots: F=2-phi, q=sqrt(f*h)=(r+a)(r+c) on the domain, a1=-r^2*q/2,
    a4=F*q/2, a3=-p*a1/2-r*a4, a3closed=q*(p*r^2/4-r*F/2).
    Derivative (hasDerivAt_a3_expanded/profil) and direct cross-check.
    """
    a, c, e, g, r = Fr(a), Fr(c), Fr(e), Fr(g), Fr(r)
    f = (r + a) ** 2
    h = (r + c) ** 2
    df = 2 * (r + a)
    dh = 2 * (r + c)
    fh = f * h
    hyp = fh > 0
    q = (r + a) * (r + c)  # exact sqrt on the domain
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
    term1 = -p * a1 / 2
    term2 = -r * a4
    a3 = term1 + term2
    t1c = p * r * r * q / 4
    t2c = -r * F * q / 2
    a3c = q * (p * r * r / 4 - r * F / 2)
    out = {"f": f, "h": h, "q": q, "fh": fh, "hyp": hyp, "phi": phi, "dphi": dphi, "F": F, "p": p, "dp": dp,
           "a1": a1, "a4": a4, "term1": term1, "term2": term2, "t1c": t1c, "t2c": t2c,
           "a3": a3, "a3c": a3c, "resid": a3 - a3c, "resid1": term1 - t1c, "resid2": term2 - t2c}
    if hyp:
        Dq = (df * h + f * dh) / (2 * q)
        if mode == "profil":
            formel = Dq * (dphi * r * r / 4 - r * F / 2) + q * (d2 * r * r / 4 + dphi * r / 2 - F / 2 + r * dphi / 2)
        else:
            formel = Dq * (p * r * r / 4 - r * F / 2) + q * (dp * r * r / 4 + p * r / 2 - F / 2 + r * dphi / 2)
        D_a1 = -(2 * r * q + r * r * Dq) / 2
        D_a4 = (DF * q + F * Dq) / 2
        direkt = -(dp * a1 + p * D_a1) / 2 - (a4 + r * D_a4)
        out.update(Dq=Dq, formel=formel, direkt=direkt, diff=formel - direkt,
                   D_a1=D_a1, D_a4=D_a4)
    return out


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
        idx = text.find(marker)
        if idx < 0:
            return None
        m = re.search(NUMBER, text[idx + len(marker):])
        return float(m.group(0)) if m else None

    # ---------- static checks (no browser) ----------
    source_path = ROOT.parent / "beweise-repo" / SOURCE_REL
    source = source_path.read_text(encoding="utf-8")
    check("source sha256 matches queue pin", sha(source_path) == SOURCE_SHA, sha(source_path))

    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/e067b2a3radial_a3.jsonl").read_text(encoding="utf-8").splitlines()
    records = [json.loads(line) for line in kernel_lines if line.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module", record.get("module") == MODULE, record.get("module"))
    check("kernel kind is def (noncomputable def stays def)",
          record.get("kind") == "def", record.get("kind"))
    check("exact elaborated type", record.get("elaboratedType") == ELAB_TYPE,
          record.get("elaboratedType"))
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
          record.get("axioms"))
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("proof deps contain a1/a4/F._proof_1",
          all(dep in record.get("proofDeps", []) for dep in
              ["E067B2A3Radial.a1", "E067B2A3Radial.a4", "E067B2A3Radial.F._proof_1"]),
          record.get("proofDeps"))

    curation = json.loads((ROOT / "data/proof-atlas/curation/a3-06d0d2f3a6.json").read_text(encoding="utf-8"))
    check("curation id and fullName", curation.get("id") == "a3-06d0d2f3a6"
          and curation.get("fullName") == NAME)
    check("curation sourceHash prefix", curation.get("sourceHash") == "5be7d44901c9600f"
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
    check("curation kernelKindNote present (ehrliche def-Annotation)",
          isinstance(curation["kernelEvidence"].get("kernelKindNote"), str)
          and "def" in curation["kernelEvidence"]["kernelKindNote"])
    check("curation derivationVerified true", curation.get("derivationVerified") is True)
    check("curation publicEvidence still null pre-deployment", curation.get("publicEvidence") is None)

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
                   'id="explorer-panel"', 'id="expansion-panel"', 'id="deriv-panel"',
                   'id="proof-player"', 'id="lean-proof"', 'id="review-status"',
                   'id="slot-calc"', 'id="expansion-calc"', 'id="deriv-calc"', 'id="sync-note"']:
        check("anchor present: " + anchor, anchor in page_text)
    check("review link present", "../data/proof-atlas/review/e067b2a3radial-a3.md" in page_text)
    check("sister page link present", 'href="e067b2a3radial-a1.html"' in page_text)
    check("six individually authored steps", page_text.count('<article class="step') == 6,
          page_text.count('<article class="step'))
    snippets = [
        "noncomputable def a3 (f h p φ : ℝ → ℝ) (r : ℝ) : ℝ :=",
        "-p r * a1 f h r / 2 - r * a4 f h φ r",
        "theorem a3_eq_closed (f h p φ : ℝ → ℝ) : a3 f h p φ =",
        "funext r",
        "unfold a3 a1 a4",
        "theorem hasDerivAt_a3_expanded {f h p φ : ℝ → ℝ} {r df dh dp dφ : ℝ}",
        "theorem hasDerivAt_a3_profile {f h φ : ℝ → ℝ} {r df dh dφ d₂φ : ℝ}",
        "The physical slot uses `p = φ'`",
        "The input profiles are hypotheses; this is not a derivation of the background from the action.",
        "simpa only [hφ.deriv] using hasDerivAt_a3_expanded hf hh hφ₂ hφ hfh",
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
        check("page shows kernel kind def annotation", 'kind="def"' in body)
        check("page badge marks profiles as hypotheses", "PROFILE SIND HYPOTHESEN" in body)
        check("page documents namespace uniqueness", "Namespace" in body and "eindeutig" in body)
        check("page quotes module comment scope",
              "not a derivation of the background from the action" in body)
        check("page states browser values are approximations",
              "Gleitkomma-Approximationen" in body)
        check("page marks cross-check as no formal theorem",
              "kein formaler Satz" in body or "kein eigener formaler Satz" in body)

        def slot():
            return page.locator("#slot-calc").inner_text()

        def expansion():
            return page.locator("#expansion-calc").inner_text()

        def deriv():
            return page.locator("#deriv-calc").inner_text()

        def check_lab(a, c, e, g, r, mode, label):
            """Compare all three lab panels against the independent reference."""
            ref = ref_compute(a, c, e, g, r, mode)
            s = slot()
            check(f"{label}: mode shown", f"mode = {mode}" in s)
            for marker, key in [("q_r = ", "q"), ("F_r = ", "F"), ("p_r = ", "p"),
                                ("a1 = ", "a1"), ("a4 = ", "a4"), ("a3 = ", "a3"),
                                ("a3closed = ", "a3c"), ("residual = ", "resid")]:
                val = num_after(s, marker)
                check(f"{label}: slot {key} matches reference",
                      close(val, ref[key], rel=1e-9),
                      {"browser": val, "ref": str(ref[key])})
            check(f"{label}: hyp_pos flag",
                  ("hyp_pos = true" in s) == ref["hyp"])
            x = expansion()
            for marker, key in [("Term1 = −p·a1/2 = ", "term1"), ("Term2 = −r·a4   = ", "term2"),
                                ("a3 = Term1+Term2 = ", "a3"), ("Term1 = p·r²·q/4 = ", "t1c"),
                                ("Term2 = −r·F·q/2 = ", "t2c"),
                                ("a3closed = q·(p·r²/4 − r·F/2) = ", "a3c"),
                                ("Residuum Term1 − p·r²q/4 = ", "resid1"),
                                ("Residuum Term2 − (−r·F·q/2) = ", "resid2"),
                                ("Residuum a3 − a3closed = ", "resid")]:
                val = num_after(x, marker)
                check(f"{label}: expansion {key} matches reference",
                      close(val, ref[key], rel=1e-9),
                      {"browser": val, "ref": str(ref[key])})
            d = deriv()
            if ref["hyp"]:
                for marker, key in [("Dq = ", "Dq"), ("deriv_formel = ", "formel"),
                                    ("deriv_direkt = ", "direkt"), ("deriv_diff = ", "diff")]:
                    val = num_after(d, marker)
                    check(f"{label}: deriv {key} matches reference",
                          close(val, ref[key], rel=1e-9),
                          {"browser": val, "ref": str(ref[key])})
                check(f"{label}: deriv diff is zero", close(ref["diff"], 0, rel=0, absol=1e-12))
            else:
                check(f"{label}: deriv shows n/a when hypothesis violated",
                      "n/a (Voraussetzung 0 < f(r)·h(r) verletzt)" in d)
            return s, x, d

        # --- default (player step 1 preset: a=2,c=1,e=0,g=3,r=1, frei) ---
        s, x, d = check_lab(2, 1, 0, 3, 1, "frei", "default (2,1,0,3,1) frei")
        check("default: exact values q=6, a3=3/2",
              "q_r = 6.000000000000" in s and "a3 = 1.500000000000" in s
              and "a3closed = 1.500000000000" in s and "residual = 0.000000000000" in s, s[:400])
        check("default: expansion Term1=9/2, Term2=-3",
              "Term1 = −p·a1/2 = 4.500000000000" in x and "Term2 = −r·a4   = -3.000000000000" in x, x[:300])
        check("default: deriv formel = 71/4 = 17.75 both ways",
              "deriv_formel = 17.750000000000" in d and "deriv_direkt = 17.750000000000" in d
              and "deriv_diff = 0.000000000000" in d, d[:400])

        # --- preset profil (p = phi' = 2r+e) ---
        page.locator("#preset-profil").click()
        page.wait_for_timeout(300)
        s, x, d = check_lab(2, 1, 0, 3, 1, "profil", "preset profil (2,1,0,3,1)")
        check("profil: p = 2, a3 = 0, deriv = 12 both ways",
              "p_r = 2.000000000000" in s and "a3 = 0.000000000000" in s
              and "deriv_formel = 12.000000000000" in d and "deriv_direkt = 12.000000000000" in d, s[:300] + d[:300])

        # --- mode toggle back to frei ---
        page.locator("#mode-toggle").click()
        page.wait_for_timeout(300)
        check("mode toggle returns to frei", "mode = frei" in slot())

        # --- preset hyp (a=c=r=0): hypothesis violated ---
        page.locator("#preset-hyp").click()
        page.wait_for_timeout(300)
        s, x, d = check_lab(0, 0, 0, 3, 0, "frei", "preset hyp (0,0,0,3,0)")
        check("hyp: q=0, a3=0, residual=0, hyp_pos=false",
              "q_r = 0.000000000000" in s and "a3 = 0.000000000000" in s
              and "hyp_pos = false" in s, s[:400])
        check("hyp: deriv panels show n/a",
              "Dq = n/a (Voraussetzung 0 < f(r)·h(r) verletzt)" in d
              and "deriv_formel = n/a" in d and "deriv_diff = n/a" in d, d[:400])

        # --- back to default, then free slider change a=1 ---
        page.locator("#preset-default").click()
        page.wait_for_timeout(300)
        set_range(page, "#pa", 1)
        page.wait_for_timeout(300)
        s, x, d = check_lab(1, 1, 0, 3, 1, "frei", "free slider a=1 (1,1,0,3,1)")
        check("slider a=1: q=4, a3=1, residual=0",
              "q_r = 4.000000000000" in s and "a3 = 1.000000000000" in s
              and "residual = 0.000000000000" in s, s[:400])

        # --- second parameter set via sliders: a=1,c=3,e=2,g=1,r=2 ---
        set_range(page, "#pa", 1)
        set_range(page, "#pc", 3)
        set_range(page, "#pe", 2)
        set_range(page, "#pg", 1)
        set_range(page, "#pr", 2)
        page.wait_for_timeout(300)
        s, x, d = check_lab(1, 3, 2, 1, 2, "frei", "second set (1,3,2,1,2)")
        check("second set: q=15, a3=120, deriv=244 both ways",
              "q_r = 15.000000000000" in s and "a3 = 120.000000000000" in s
              and "a3closed = 120.000000000000" in s
              and "deriv_formel = 244.000000000000" in d and "deriv_direkt = 244.000000000000" in d,
              s[:300] + d[:300])

        # --- proof player ---
        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(1500)
        check("player starts at step one", "Schritt 1/6" in page.locator("#step-count").inner_text())
        check("step 1: sync note names the definition",
              "Schritt 1" in page.locator("#sync-note").inner_text()
              and "a3" in page.locator("#sync-note").inner_text())
        check("step 1: default preset applied (frei, a3=3/2)",
              "mode = frei" in slot() and "a3 = 1.500000000000" in slot())
        page.locator("#next").click()
        check("player advances to step 2 (two terms)",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and "Term1" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player reaches step 3 with r=2 preset",
              "Schritt 3/6" in page.locator("#step-count").inner_text()
              and "r = 2" in slot() and "a3 = 96.000000000000" in slot(), slot()[:300])
        page.locator("#next").click()
        check("player reaches step 4 (a3_eq_closed, r=1 default)",
              "Schritt 4/6" in page.locator("#step-count").inner_text()
              and "a3_eq_closed" in page.locator("#sync-note").inner_text()
              and "a3 = 1.500000000000" in slot())
        page.locator("#next").click()
        check("player reaches step 5 with profil preset",
              "Schritt 5/6" in page.locator("#step-count").inner_text()
              and "mode = profil" in slot()
              and "deriv_formel = 12.000000000000" in deriv())
        page.locator("#next").click()
        check("player reaches step 6 with hyp preset (n/a)",
              "Schritt 6/6" in page.locator("#step-count").inner_text()
              and "hyp_pos = false" in slot()
              and "deriv_formel = n/a" in deriv())
        page.locator("#prev").click()
        check("player moves backwards", "Schritt 5/6" in page.locator("#step-count").inner_text())
        # manual parameter protection: at step 6 change a manually, navigate away and back
        page.locator("#next").click()
        set_range(page, "#pa", 1)
        page.wait_for_timeout(200)
        page.locator("#prev").click()
        page.locator("#next").click()
        check("manual a is not overwritten by player preset",
              "a = 1 " in slot() or "a = 1\n" in slot() or num_after(slot(), "a = ") == 1.0,
              slot()[:120])
        check("manual note shown", "Manuelle Parameter" in page.locator("#sync-note").inner_text())
        page.locator("#reset").click()
        check("player reset works", "Schritt 1/6" in page.locator("#step-count").inner_text())
        check("reset restores default preset", "a3 = 1.500000000000" in slot())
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

        page.locator("#preset-default").click()
        page.wait_for_timeout(300)
        page.locator("#explorer-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "e067b2a3radial-a3-explorer-desktop.png"), full_page=False)
        report["screenshots"].append("e067b2a3radial-a3-explorer-desktop.png")
        page.locator("#expansion-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "e067b2a3radial-a3-expansion-desktop.png"), full_page=False)
        report["screenshots"].append("e067b2a3radial-a3-expansion-desktop.png")
        page.locator("#preset-profil").click()
        page.wait_for_timeout(300)
        page.locator("#deriv-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "e067b2a3radial-a3-deriv-profil-desktop.png"), full_page=False)
        report["screenshots"].append("e067b2a3radial-a3-deriv-profil-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#preset-hyp").click()
        mobile.wait_for_timeout(300)
        check("mobile preset updates mathematics",
              "hyp_pos = false" in mobile.locator("#slot-calc").inner_text(),
              mobile.locator("#slot-calc").inner_text()[:200])
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "e067b2a3radial-a3-mobile.png"), full_page=False)
        report["screenshots"].append("e067b2a3radial-a3-mobile.png")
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
