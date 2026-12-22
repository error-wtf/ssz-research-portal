#!/usr/bin/env python3
"""QA fuer die Korrekturfassungs-Seite proofs/totderiv-a3closed-korrektur.html
(Einheit a3closed-fada94f6f5, TotDeriv.a3closed aus
forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean, 7d005c89…).

Usage: python3 scripts/qa_totderiv_a3closed_korrektur_page.py BASE_URL OUT_DIR
BASE_URL ist die Portal-Basis (z. B. http://127.0.0.1:46065 oder die oeffentliche
https://error-wtf.github.io/ssz-research-portal). Schreib report.json nach OUT_DIR.
Run as user error. Browser: Playwright/Chromium (CHROMIUM_BIN, default
/usr/bin/chromium, --no-sandbox).
"""

import json
import math
import os
import re
import sys
from fractions import Fraction
from pathlib import Path

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
PAGE_REL = "proofs/totderiv-a3closed-korrektur.html"
PAGE_SHA = "304df33cb5b89fb8fda491e98e6b3d4a527d3af43f88d41b1ecf7818df71859b"
SOURCE_REL = "forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean"
SOURCE_SHA = "7d005c8948c1d7ace968862b60d2a80481004121db257f4c82dfaacb8a1771ca"
CURATION_REL = "data/proof-atlas/curation/a3closed-fada94f6f5.json"
RECEIPT_REL = "data/proof-atlas/evidence/a3closed_korrektur_7d005c89_b5b44c4/receipt.json"
REVIEW_REL = "data/proof-atlas/review/totderiv-a3closed-korrektur.md"
KERNEL_REL = "data/proof-atlas/kernel-exports/totderiv_a3closed.jsonl"
EVIDENCE_DIR = "data/proof-atlas/evidence/a3closed_korrektur_7d005c89_b5b44c4"
UNIT = "a3closed-fada94f6f5"
NAME = "TotDeriv.a3closed"
MODULE = "E067B2A3Derivative"
ELAB_TYPE = "Real → Real → Real → Real → Real"
SIGNATURE = "noncomputable def a3closed (r p F q : ℝ) : ℝ := q * (p * r ^ 2 / 4 - r * F / 2)"
NUMBER = re.compile(r"-?\d+(?:\.\d+)?")

EVIDENCE_FILES = [
    "whole-file-compile-E067B2A3Derivative.log",
    "axiom-probe-module-wide.log",
    "whole-file-kernel-export.raw.log",
    "statement-comparison-entry.json",
    "compare-statements-check.log",
    "strict-replay-quittung-excerpt.json",
]


def sha(path):
    import hashlib
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def ref_slots(r, p, F, q):
    r, p, F, q = Fraction(r), Fraction(p), Fraction(F), Fraction(q)
    a1 = -r * r * q / 2
    a4 = F * q / 2
    a3 = -p * a1 / 2 - r * a4
    t1 = p * r * r / 4
    t2 = r * F / 2
    kl = t1 - t2
    cl = q * kl
    expanded = -p * (-r * r * q / 2) / 2 - r * (F * q / 2)
    return {"a1": a1, "a4": a4, "a3": a3, "t1": t1, "t2": t2, "kl": kl,
            "a3c": cl, "resid": a3 - cl, "resid2": expanded - cl, "expanded": expanded}


def ref_deriv(r0, p0, F0, q0, r1, p1, F1, q1, x0):
    r0, p0, F0, q0 = Fraction(r0), Fraction(p0), Fraction(F0), Fraction(q0)
    r1, p1, F1, q1, x0 = Fraction(r1), Fraction(p1), Fraction(F1), Fraction(q1), Fraction(x0)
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
    return {"r": r, "p": p, "F": F, "q": q, "a1": a1, "a4": a4,
            "D_a1": D_a1, "D_a4": D_a4, "wegA": wegA, "wegB": wegB, "diff": wegA - wegB}


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"base": base, "checks": [], "consoleErrors": [], "pageErrors": [],
              "responseErrors": [], "screenshots": []}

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

    def close(actual, wanted, rel=1e-9, absol=1e-9):
        return actual is not None and math.isclose(actual, float(wanted), rel_tol=rel, abs_tol=absol)

    def wire(page, label):
        page.on("console", lambda msg: report["consoleErrors"].append(
            {"page": label, "type": msg.type, "text": msg.text}) if msg.type == "error" else None)
        page.on("pageerror", lambda error: report["pageErrors"].append({"page": label, "text": str(error)}))
        page.on("response", lambda response: report["responseErrors"].append(
            {"page": label, "status": response.status, "url": response.url}) if response.status >= 400 else None)

    def set_range(page, selector, value):
        page.locator(selector).evaluate(
            "(el,value)=>{el.value=String(value);el.dispatchEvent(new Event('input',{bubbles:true}));}", value)

    def num_after(text, marker):
        idx = text.find(marker)
        if idx < 0:
            return None
        m = NUMBER.search(text[idx + len(marker):])
        return float(m.group(0)) if m else None

    # ---------- statische Checks ----------
    source_path = ROOT.parent / "beweise-repo" / SOURCE_REL
    check("source sha256 matches pin", sha(source_path) == SOURCE_SHA, sha(source_path))
    src_lines = source_path.read_text(encoding="utf-8").splitlines()
    check("source has 203 lines", len(src_lines) == 203, len(src_lines))
    check("signature at line 101", src_lines[100] == SIGNATURE, src_lines[100])
    check("a1 at line 98", src_lines[97] == "noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2")
    check("a4 at line 99", src_lines[98] == "noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2")
    check("a3 at line 100", src_lines[99] == "noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q")
    check("a3_eq_closed at line 104",
          src_lines[103] == "theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by")

    records = [json.loads(line) for line in (ROOT / KERNEL_REL).read_text(encoding="utf-8").splitlines()
               if line.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module", record.get("module") == MODULE, record.get("module"))
    check("kernel kind is def", record.get("kind") == "def", record.get("kind"))
    check("exact elaborated type", record.get("elaboratedType") == ELAB_TYPE, record.get("elaboratedType"))
    check("typeDeps [Real]", record.get("typeDeps") == ["Real"], record.get("typeDeps"))
    check("standard axioms only",
          set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
          record.get("axioms"))
    check("public non-internal record",
          record.get("isPrivate") is False and record.get("isInternal") is False)
    proof_deps = record.get("proofDeps", [])
    check("proof deps contain the two OfNat helper lemmas",
          any("a3closed._proof_1" in str(d) for d in proof_deps)
          and any("a1._proof_1" in str(d) for d in proof_deps), proof_deps)
    check("proof deps contain no fachliche Slot-Abhaengigkeit",
          not any(str(d) in {NAME + ".a1", NAME + ".a4", NAME + ".a3",
                             "TotDeriv.a1", "TotDeriv.a4", "TotDeriv.a3"} for d in proof_deps),
          proof_deps)

    curation = json.loads((ROOT / CURATION_REL).read_text(encoding="utf-8"))
    check("curation id and fullName", curation.get("id") == UNIT
          and curation.get("fullName") == NAME)
    check("curation sourceHash prefix", curation.get("sourceHash") == "7d005c8948c1d7ac"
          and curation.get("fullSourceSha256") == SOURCE_SHA)
    check("curation sourceCommit", curation.get("sourceCommit")
          == "b5b44c41028742449ac9ce5bdf80b3219718f2b6")
    check("curation kernelEvidence sha matches file",
          curation["kernelEvidence"]["sha256"] == sha(ROOT / KERNEL_REL))
    check("curation replayEvidence sha matches file",
          curation["replayEvidence"]["sha256"] == sha(ROOT / RECEIPT_REL))
    for fname in EVIDENCE_FILES:
        rel = f"{EVIDENCE_DIR}/{fname}"
        entry = next((v for v in curation["replayEvidence"].values()
                      if isinstance(v, dict) and v.get("path") == rel), None)
        check(f"curation evidence entry {fname}", entry is not None
              and entry.get("sha256") == sha(ROOT / rel), rel)
    check("curation detailPage/proofPlayer/visualization anchors",
          curation["detailPage"] == {"path": PAGE_REL, "anchor": "theorem-detail"}
          and curation["proofPlayer"] == {"path": PAGE_REL, "anchor": "proof-player"}
          and curation["visualization"] == {"path": PAGE_REL, "anchor": "visualization"})
    check("curation sisterPageNote references sister page and both sister items",
          isinstance(curation.get("sisterPageNote"), str)
          and "proofs/totderiv-a3closed.html" in curation["sisterPageNote"]
          and "a3closed-1122fca9d3" in curation["sisterPageNote"]
          and "a3closed-48a02cfd15" in curation["sisterPageNote"])
    check("curation derivation is 7 nonempty strings",
          isinstance(curation.get("derivation"), list) and len(curation["derivation"]) == 7
          and all(isinstance(s, str) and s.strip() for s in curation["derivation"]))
    check("curation explanation present", isinstance(curation.get("explanation"), str)
          and curation["explanation"].strip())
    check("curation derivationVerified true", curation.get("derivationVerified") is True)
    check("curation review block complete",
          curation.get("review", {}).get("status") == "verified"
          and isinstance(curation.get("review", {}).get("reviewer"), str)
          and curation["review"]["reviewer"].strip()
          and curation.get("review", {}).get("evidence") == REVIEW_REL
          and (ROOT / REVIEW_REL).is_file())
    check("curation publicEvidence still null pre-deployment",
          curation.get("publicEvidence") is None)

    receipt = json.loads((ROOT / RECEIPT_REL).read_text(encoding="utf-8"))
    check("receipt unit and declaration", receipt.get("unit") == UNIT
          and receipt.get("declaration") == NAME)
    check("receipt whole-file compile exit 0",
          receipt["freshWholeFileCompile"]["exitCode"] == 0)
    check("receipt target record equals pinned export",
          receipt["kernelExport"]["targetRecordEqualsPinnedExport"] is True)
    check("receipt module-wide probe has 20 declarations",
          len(receipt["moduleWideAxiomProbe"]["declarations"]) == 20)
    check("receipt target record matches pinned file",
          receipt["kernelExport"]["targetRecord"] == record)
    compile_log = (ROOT / EVIDENCE_DIR / "whole-file-compile-E067B2A3Derivative.log").read_text(encoding="utf-8")
    check("compile log has no sorryAx", "sorryAx" not in compile_log)
    check("compile log documents own #print outputs (deriv theorems)",
          "deriv_a3_prule" in compile_log and "deriv_forms_consistent" in compile_log)

    page_path = ROOT / PAGE_REL
    check("page sha matches generator output", sha(page_path) == PAGE_SHA, sha(page_path))
    page_text = page_path.read_text(encoding="utf-8")
    check("no soft hyphens in page", "\u00ad" not in page_text)
    check("no absolute local paths in page",
          not re.search(r"/[h]ome/|/[t]mp/|/[r]oot/", page_text))
    check("no cyrillic characters in page", not re.search(r"[\u0400-\u04FF]", page_text))
    check("no CJK characters in page", not re.search(r"[\u3000-\u9FFF\uAC00-\uD7AF]", page_text))
    check("no soft hyphens in curation", "\u00ad" not in json.dumps(curation, ensure_ascii=False))
    check("no absolute local paths in curation",
          not re.search(r"/[h]ome/|/[t]mp/|/[r]oot/", json.dumps(curation)))
    for anchor in ["theorem-detail", "proof-player", "visualization", "deriv-panel",
                   "deriv-calc", "slot-calc", "terms-svg", "curve-svg", "step-calc",
                   "lean-proof", "copy-proof"]:
        check(f"page anchor id=\"{anchor}\"", f'id="{anchor}"' in page_text, anchor)
    check("page has 7 player steps", page_text.count('<article class="step') == 7,
          page_text.count('<article class="step'))
    check("page documents queue item", UNIT in page_text)
    check("page documents korrektur source path", SOURCE_REL in page_text)
    check("page documents name collision",
          "a3closed-1122fca9d3" in page_text and "a3closed-48a02cfd15" in page_text)
    check("page badge marks whole-file compile success",
          "GANZDATEI KOMPILIERT (EXIT 0)" in page_text)
    m = re.search(r'<pre id="lean-proof">(.*?)</pre>', page_text, re.DOTALL)
    check("lean-proof block present", m is not None)
    import html as _html
    check("source embed byte-exact", _html.unescape(m.group(1)) == source_path.read_text(encoding="utf-8"))
    for href in re.findall(r'href="(\.\./[^"]+)"', page_text):
        target = (ROOT / "proofs" / href).resolve()
        check("link target exists: " + href, target.is_file(), href)

    # Fraction-Referenzmath: Identitaeten exakt
    for params in [(2, 3, 1, 4), (1, -2, 3, -4), (0, 5, 7, 3), (2, 3, 1, 0),
                   (Fraction(1, 4), Fraction(-1, 2), Fraction(3, 4), Fraction(5, 4))]:
        ref = ref_slots(*params)
        check(f"reference identity a3 == a3closed {params}",
              ref["resid"] == 0 and ref["resid2"] == 0 and ref["expanded"] == ref["a3c"])
    for params in [(1, 2, -1, 3, 1, Fraction(1, 2), Fraction(-1, 2), Fraction(1, 4), 1),
                   (0, 0, 0, 0, 0, 0, 0, 0, 0),
                   (Fraction(5, 2), Fraction(-5, 4), Fraction(3, 4), Fraction(-7, 2),
                    Fraction(1, 4), Fraction(-3, 4), Fraction(3, 2), Fraction(-5, 4), 2)]:
        ref = ref_deriv(*params)
        check(f"reference deriv wegA == wegB {params}", ref["diff"] == 0,
              f"wegA={ref['wegA']} wegB={ref['wegB']}")

    # ---------- Browser-Checks ----------
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"])
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "desktop")
        page.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(1500)
        check("seven steps render", page.locator(".step").count() == 7,
              page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page badge marks version status", "GANZDATEI KOMPILIERT (EXIT 0)" in body)
        check("page documents name collision transparently", "Namenskollision" in body)
        check("page states STRENG_NANODA", "STRENG_NANODA" in body)
        check("page states dyadic exactness", "dyadisch" in body)

        def slot():
            return page.locator("#slot-calc").inner_text()

        def stepcalc():
            return page.locator("#step-calc").inner_text()

        def derivtext():
            return page.locator("#deriv-calc").inner_text()

        def check_lab(r, p, F, q, label):
            set_range(page, "#r", r)
            set_range(page, "#p", p)
            set_range(page, "#F", F)
            set_range(page, "#q", q)
            page.wait_for_timeout(120)
            ref = ref_slots(r, p, F, q)
            text = slot()
            check(f"{label}: a1 value", close(num_after(text, "a1(r,q) = -r^2*q/2 = "), ref["a1"]), text[:200])
            check(f"{label}: a4 value", close(num_after(text, "a4(F,q) = F*q/2 = "), ref["a4"]))
            check(f"{label}: a3 value", close(num_after(text, "a3(r,p,F,q) = -p*a1/2 - r*a4 = "), ref["a3"]))
            check(f"{label}: a3closed value", close(num_after(text, "a3closed = q*Klammer = "), ref["a3c"]))
            resid = num_after(text, "Residuum a3 - a3closed = ")
            check(f"{label}: residual exactly 0 (dyadic)", resid == 0.0 and "exakt 0" in text, f"resid={resid}")
            check(f"{label}: terms svg has 4 bars", page.locator("#terms-svg rect").count() == 4)
            check(f"{label}: curve svg has 2 paths and 1 marker",
                  page.locator("#curve-svg path").count() == 2
                  and page.locator("#curve-svg circle").count() == 1)

        check_lab(2, 3, 1, 4, "default r=2,p=3,F=1,q=4")
        check_lab(1, -2, 3, -4, "vorzeichenmix r=1,p=-2,F=3,q=-4")
        check_lab(2, 3, 1, 0, "q=0 degeneriert")
        check_lab(0.25, -0.5, 0.75, 1.25, "dyadische Feinwerte")

        def check_deriv(r0, p0, F0, q0, r1, p1, F1, q1, x0, label):
            for sel, val in [("#r0", r0), ("#p0", p0), ("#F0", F0), ("#q0", q0),
                             ("#r1", r1), ("#p1", p1), ("#F1", F1), ("#q1", q1), ("#x0", x0)]:
                set_range(page, sel, val)
            page.wait_for_timeout(150)
            ref = ref_deriv(r0, p0, F0, q0, r1, p1, F1, q1, x0)
            text = derivtext()
            check(f"{label}: deriv panel present", len(text) > 80, text[:120])
            check(f"{label}: wegA value (Toleranz 0.001 wg. Anzeige-Rundung)",
                  close(num_after(text, "Weg A (deriv_a3_prule): D(a3) = "), ref["wegA"], absol=0.001),
                  text[:300])
            check(f"{label}: wegB value (Toleranz 0.001)",
                  close(num_after(text, "Weg B (deriv_a3closed_explicit): D(a3closed) = "), ref["wegB"], absol=0.001))
            diff = num_after(text, "Differenz Weg A - Weg B = ")
            check(f"{label}: diff displays exactly 0", diff == 0.0, f"diff={diff}")
            check(f"{label}: exakt-0-Hinweis sichtbar", "exakt 0" in text, text[-160:])
            check(f"{label}: reference diff exactly 0 (Fraction)", ref["diff"] == 0)

        check_deriv(1, 2, -1, 3, 1, 0.5, -0.5, 0.25, 1, "deriv defaults")
        check_deriv(0, 0, 0, 0, 0, 0, 0, 0, 0, "deriv alle null")
        check_deriv(2.5, -1.25, 0.75, -3.5, 0.25, -0.75, 1.5, -1.25, 2, "deriv gemischt")
        check_deriv(-4, 3.25, -2.5, 1.75, -1.5, 2.25, -0.25, 0.5, -3, "deriv negativ")

        # Proof-Player-Synchronisation
        page.click("#reset")
        page.wait_for_timeout(150)
        check("player reset shows step 1",
              page.locator(".step.active h3").inner_text().startswith("1."))
        check("step-calc shows Schritt 1", "Schritt 1" in stepcalc(), stepcalc()[:80])
        markers = ["Schritt 1", "Schritt 2", "Schritt 3", "Schritt 4",
                   "Schritt 5", "Schritt 6", "Schritt 7"]
        for i in range(1, 7):
            page.click("#next")
            page.wait_for_timeout(150)
            active = page.locator(".step.active h3").inner_text()
            check(f"player next -> step {i + 1}", active.startswith(f"{i + 1}."), active)
            check(f"step-calc syncs to Schritt {i + 1}", markers[i] in stepcalc(), stepcalc()[:80])
        check("step-count shows 7/7", "7/7" in page.locator("#step-count").inner_text(),
              page.locator("#step-count").inner_text())
        # Schritt 5 (Index 4): Weg A mit aktuellen Deriv-Werten
        sc = stepcalc()
        check("step 7 shows konsistenz diff 0",
              "Schritt 7" in sc and num_after(sc, "Weg A - Weg B = ") == 0.0, sc[:200])
        page.click("#prev")
        page.wait_for_timeout(150)
        check("player prev -> step 6",
              page.locator(".step.active h3").inner_text().startswith("6."))

        # Mobile Viewport
        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1200)
        check("mobile: seven steps render", mobile.locator(".step").count() == 7)
        check("mobile: deriv panel sichtbar", mobile.locator("#deriv-panel").is_visible())
        check("mobile: kernel name sichtbar", NAME in mobile.locator("body").inner_text())
        mobile.screenshot(path=str(out / "mobile.png"), full_page=False)
        report["screenshots"].append("mobile.png")
        page.screenshot(path=str(out / "desktop.png"), full_page=False)
        report["screenshots"].append("desktop.png")
        browser.close()

    _write_report()
    total = len(report["checks"])
    print(f"QA_OK {total}/{total} checks passed; base={base}")
    print("REPORT", out / "report.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
