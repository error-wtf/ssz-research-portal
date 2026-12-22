#!/usr/bin/env python3
"""Browser and independent mathematics checks for the TotDeriv.a3_eq_closed
page of the 3195a7bc file version (unit a3_eq_closed-511415a241, eigen/ssz
indexing; SHARED unchanged page with sister unit a3_eq_closed-23777376cc (projekte),
byte-identical source file; anhaengung per a1-family pattern).

Usage: python3 scripts/qa_totderiv_a3_eq_closed_3195a7bc_eigen_ssz_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently with exact rational arithmetic
(Fraction): the identity mathematics (a1 = -r^2*q/2, a4 = F*q/2,
a3 = -p*a1/2 - r*a4 = Term1 + Term2, a3closed = q*(p*r^2/4 - r*F/2),
ring normal form p*r^2*q/4 - r*F*q/2) is re-implemented from the Lean
definitions, not imported from the page JS. Static checks verify the kernel
record (kind='theorem'!), the curation record hashes, the byte-exact
COMPLETE embedded Lean source (full module comment and #print tail
included), the honest version status (the 3195a7bc WHOLE FILE does not
compile, but this theorem's proof script is intact and was really compiled
via the minimal excerpt; no compile/replay success may be claimed for the
whole file) and the absence of soft hyphens / absolute local paths /
cyrillic / CJK characters.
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
NAME = "TotDeriv.a3_eq_closed"
MODULE = "E067B2A3Derivative"
PAGE_REL = "proofs/totderiv-a3-eq-closed-3195a7bc.html"
SOURCE_REL = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
SOURCE_SHA = "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a"
CURATION_REL = "data/proof-atlas/curation/a3_eq_closed-511415a241.json"
ELAB_TYPE = "∀ (r p F q : Real), Eq (TotDeriv.a3 r p F q) (TotDeriv.a3closed r p F q)"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def ref_slots(r, p, F, q):
    r, p, F, q = Fr(r), Fr(p), Fr(F), Fr(q)
    a1 = -r * r * q / 2
    a4 = F * q / 2
    t1 = -p * a1 / 2
    t2 = -r * a4
    a3 = t1 + t2
    a3c = q * (p * r * r / 4 - r * F / 2)
    e1 = p * r * r * q / 4
    e2 = r * F * q / 2
    return {"a1": a1, "a4": a4, "t1": t1, "t2": t2, "a3": a3, "a3c": a3c,
            "e1": e1, "e2": e2, "expanded": e1 - e2,
            "resid": a3 - a3c, "resid2": (e1 - e2) - a3c}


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

    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/totderiv_a3_eq_closed.jsonl").read_text(encoding="utf-8").splitlines()
    records = [json.loads(line) for line in kernel_lines if line.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module", record.get("module") == MODULE, record.get("module"))
    check("kernel kind is theorem (lemma/theorem elaborates as thmInfo)",
          record.get("kind") == "theorem", record.get("kind"))
    check("exact elaborated type", record.get("elaboratedType") == ELAB_TYPE,
          record.get("elaboratedType"))
    check("typeDeps [Real, Eq, TotDeriv.a3, TotDeriv.a3closed]",
          record.get("typeDeps") == ["Real", "Eq", "TotDeriv.a3", "TotDeriv.a3closed"],
          record.get("typeDeps"))
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
          record.get("axioms"))
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("proof deps contain a3/a3closed",
          all(dep in record.get("proofDeps", []) for dep in
              ["TotDeriv.a3", "TotDeriv.a3closed"]),
          record.get("proofDeps"))

    curation = json.loads((ROOT / CURATION_REL).read_text(encoding="utf-8"))
    check("curation id and fullName", curation.get("id") == "a3_eq_closed-511415a241"
          and curation.get("fullName") == NAME)
    check("curation sourceHash prefix", curation.get("sourceHash") == "3195a7bce959c8f5"
          and curation.get("fullSourceSha256") == SOURCE_SHA)
    check("curation kernelEvidence sha matches file",
          curation["kernelEvidence"]["sha256"] == sha(ROOT / curation["kernelEvidence"]["path"]))
    check("curation replayEvidence sha matches file",
          curation["replayEvidence"]["sha256"] == sha(ROOT / curation["replayEvidence"]["path"]))
    for field in ["compileAttemptLog", "minimalExcerptCompileLog", "excerptKernelExportLog",
                  "excerptAxiomProbeLog", "korrekturCompileLog", "korrekturKernelExportLog",
                  "strictReplayExcerpt", "statementComparisonEntry", "statementComparisonCheckLog"]:
        entry = curation["replayEvidence"][field]
        check(f"curation {field} sha matches file",
              entry["sha256"] == sha(ROOT / entry["path"]), entry["path"])
    check("curation detailPage/proofPlayer/visualization anchors",
          curation["detailPage"] == {"path": PAGE_REL, "anchor": "theorem-detail"}
          and curation["proofPlayer"] == {"path": PAGE_REL, "anchor": "proof-player"}
          and curation["visualization"] == {"path": PAGE_REL, "anchor": "visualization"})
    check("curation derivation is a nonempty list of strings",
          isinstance(curation.get("derivation"), list) and len(curation["derivation"]) >= 5
          and all(isinstance(s, str) and s.strip() for s in curation["derivation"]))
    check("curation explanation present", isinstance(curation.get("explanation"), str)
          and len(curation["explanation"]) > 500)
    check("curation kernelEvidence note present (ehrliche theorem-Annotation)",
          isinstance(curation["kernelEvidence"].get("note"), str)
          and len(curation["kernelEvidence"]["note"]) > 100
          and "theorem" in curation["kernelEvidence"]["note"])
    check("curation replayEvidence note documents VORLAGE_GEPRUEFT only",
          isinstance(curation["replayEvidence"].get("note"), str)
          and "VORLAGE_GEPRUEFT" in curation["replayEvidence"]["note"])
    check("curation derivationVerified true", curation.get("derivationVerified") is True)
    check("curation publicEvidence still null pre-deployment", curation.get("publicEvidence") is None)
    check("receipt has no self-referential self-hash",
          "receiptSha256" not in json.loads(
              (ROOT / curation["replayEvidence"]["path"]).read_text(encoding="utf-8"))
          .get("evidenceFiles", {}))

    page_text = (ROOT / PAGE_REL).read_text(encoding="utf-8")
    check("no soft hyphens in page", "\u00ad" not in page_text)
    check("no absolute local paths in page",
          not re.search(r"/[h]ome/", page_text) and not re.search(r"/[t]mp/", page_text)
          and not re.search(r"/[r]oot/", page_text))
    check("no cyrillic characters in page",
          not any(0x400 <= ord(ch) <= 0x4FF for ch in page_text))
    check("no CJK characters in page",
          not any(0x4E00 <= ord(ch) <= 0x9FFF or 0x3040 <= ord(ch) <= 0x30FF
                  or 0xAC00 <= ord(ch) <= 0xD7AF for ch in page_text))
    check("no soft hyphens in curation", "\u00ad" not in json.dumps(curation, ensure_ascii=False))
    check("no absolute local paths in curation", not re.search(r"/[h]ome/", json.dumps(curation)))
    m = re.search(r'<pre id="lean-proof">(.*?)</pre>', page_text, re.DOTALL)
    check("lean-proof block present", m is not None)
    embedded = html.unescape(m.group(1))
    check("embedded Lean source byte-exact AND complete (incl. module comment and #print tail)",
          embedded == source,
          {"embedded_len": len(embedded), "source_len": len(source)})
    check("embedded source includes the #print axioms tail", "#print axioms TotDeriv.one" in embedded)
    check("embedded source includes the full module comment (Kernsaetze)", "Kernsaetze" in embedded)
    for anchor in ['id="theorem-detail"', 'id="version-status"', 'id="definition-panel"',
                   'id="visualization"', 'id="explorer-panel"', 'id="expansion-panel"',
                   'id="proof-player"', 'id="lean-proof"', 'id="review-status"',
                   'id="identity-calc"', 'id="expansion-calc"', 'id="sync-note"']:
        check("anchor present: " + anchor, anchor in page_text)
    check("review link present (shared page links sister review doc)",
          "../data/proof-atlas/review/totderiv-a3-eq-closed-3195a7bc-projekte.md" in page_text)
    check("curation review evidence is own eigen-ssz doc and exists",
          curation.get("review", {}).get("evidence")
          == "data/proof-atlas/review/totderiv-a3-eq-closed-3195a7bc-eigen-ssz.md"
          and (ROOT / curation["review"]["evidence"]).exists())
    check("sister page link present (def unit, same version)", 'href="totderiv-a3-3195a7bc.html"' in page_text)
    check("sister page link present (korrektur version)", 'href="totderiv-a3.html"' in page_text)
    check("evidence receipt link present",
          "../data/proof-atlas/evidence/a3_eq_closed_projekte_3195a7bc_91657a9/receipt.json" in page_text)
    check("four individually authored steps", page_text.count('<article class="step') == 4,
          page_text.count('<article class="step'))
    snippets = [
        "theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by",
        "  simp only [a3, a1, a4, a3closed]",
        "noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q",
        "noncomputable def a3closed (r p F q : ℝ) : ℝ := q * (p * r ^ 2 / 4 - r * F / 2)",
        "theorem deriv_a3_eq_closed (T : TotDeriv) (r p F q : ℝ) :",
        "Extern, NICHT hier bewiesen: die numerische Abdeckung der konkreten",
    ]
    for snippet in snippets:
        check("original Lean snippet preserved: " + snippet[:44],
              snippet in source and snippet in embedded)

    # LaTeX block integrity (single backslashes only).
    m_latex = re.search(r'<details><summary>Exakte LaTeX-Quelle</summary><pre>(.*?)</pre></details>',
                        page_text, re.DOTALL)
    check("LaTeX details block present", m_latex is not None)
    latex_block = html.unescape(m_latex.group(1))
    check("LaTeX block has no double backslashes", "\\\\" not in latex_block,
          repr(latex_block[:80]))
    check("LaTeX block contains single-backslash commands",
          "\\frac" in latex_block and "\\mathbb{R}" in latex_block)

    # Honest version status: whole file does not compile, but THIS theorem is
    # intact (real excerpt compile); no compile/replay success for the whole
    # file may be claimed.
    check("page documents the 9 compile errors of the whole file",
          "9 Fehler" in page_text and "78, 80, 88, 116, 128, 131, 151, 168, 186" in page_text)
    check("page states VORLAGE_GEPRUEFT (not STRENG_NANODA) for the whole file",
          "VORLAGE_GEPRUEFT" in page_text)
    check("page states STRENG_NANODA only bound to the korrektur version",
          page_text.count("STRENG_NANODA") >= 1 and "7d005c89" in page_text)
    check("badge marks whole file as not compiling but theorem intact",
          "GESAMTDATEI KOMPILIERT NICHT" in page_text and "INTAKTEM BEWEIS" in page_text)
    check("page states sorryAx delimitation (other theorems affected, this one not)",
          "sorryAx" in page_text)
    check("record comparison convention documented (deep-JSON, not byte-wise)",
          "deep-JSON" in page_text and "nicht byte-weise" in page_text)
    check("page documents the genuine excerpt compile with proof (exit 0)",
          "Exit 0" in page_text and "98–107" in page_text)

    # Player integration pattern: inline JS must NOT bind the player controls
    # (proof-page.js owns them); it must listen to the 'proofstep' event.
    m_js = re.search(r'<script>\n(.*?)\n</script>', page_text, re.DOTALL)
    check("inline JS block present", m_js is not None)
    js = m_js.group(1)
    check("inline JS does not double-bind player controls",
          "getElementById('prev')" not in js and "$('prev')" not in js
          and "addEventListener('click'" not in js)
    check("inline JS listens to the proofstep event", "proofstep" in js)

    # Link-target existence (a present link with a missing target is an
    # honesty issue). All local href targets must exist on disk.
    for href in re.findall(r'href="(\.\./[^"]+)"', page_text):
        target = (ROOT / "proofs" / href).resolve()
        check("link target exists: " + href, target.is_file(), href)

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
        check("four steps render", page.locator(".step").count() == 4, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page badge marks version status",
              "GESAMTDATEI KOMPILIERT NICHT" in body and "INTAKTEM BEWEIS" in body)
        check("page documents name collision transparently", "Namenskollision" in body)
        check("page states browser values are approximations",
              "Gleitkomma-Approximationen" in body)
        check("page states strict replay status VORLAGE_GEPRUEFT", "VORLAGE_GEPRUEFT" in body)

        def identity():
            return page.locator("#identity-calc").inner_text()

        def expansion():
            return page.locator("#expansion-calc").inner_text()

        def check_labs(r, p, F, q, label):
            """Compare both lab panels against the independent reference."""
            sref = ref_slots(r, p, F, q)
            s = identity()
            for marker, key in [("a1 = -r^2*q/2 = ", "a1"), ("a4 = F*q/2   = ", "a4"),
                                ("\n  a3 = ", "a3"), ("\n  a3closed = ", "a3c"),
                                ("Residuum a3 - a3closed = ", "resid")]:
                val = num_after(s, marker)
                check(f"{label}: identity {key} matches reference",
                      close(val, sref[key], rel=1e-9),
                      {"browser": val, "ref": str(sref[key])})
            x = expansion()
            for marker, key in [("Term1 = -p*a1/2 = ", "t1"), ("Term2 = -r*a4   = ", "t2"),
                                ("a3 = Term1 + Term2 = ", "a3"),
                                ("a3closed = q*(p*r^2/4 - r*F/2) = ", "a3c"),
                                ("  p*r^2*q/4 = ", "e1"), ("  r*F*q/2   = ", "e2"),
                                ("  expandiert = ", "expanded"),
                                ("Residuum a3 - a3closed = ", "resid"),
                                ("Residuum expandiert - a3closed = ", "resid2")]:
                val = num_after(x, marker)
                check(f"{label}: expansion {key} matches reference",
                      close(val, sref[key], rel=1e-9),
                      {"browser": val, "ref": str(sref[key])})
            return s, x

        # --- default (r=2,p=3,F=1,q=4) ---
        s, x = check_labs(2, 3, 1, 4, "default")
        check("default: exact values a1=-8, a4=2, a3=8, a3closed=8, residual=0",
              "a1 = -r^2*q/2 = -8.000000000000" in s and "a4 = F*q/2   = 2.000000000000" in s
              and "\n  a3 = 8.000000000000" in s and "\n  a3closed = 8.000000000000" in s
              and "Residuum a3 - a3closed = 0.000000000000" in s, s[:400])
        check("default: expansion Term1=12, Term2=-4, a3=8, e1=12, e2=4, expanded=8",
              "Term1 = -p*a1/2 = 12.000000000000" in x
              and "Term2 = -r*a4   = -4.000000000000" in x
              and "a3 = Term1 + Term2 = 8.000000000000" in x
              and "  p*r^2*q/4 = 12.000000000000" in x
              and "  r*F*q/2   = 4.000000000000" in x
              and "  expandiert = 8.000000000000" in x, x[:500])

        # --- preset phi (F = 2−φ, irrational): residual must stay ~0 ---
        page.locator("#preset-phi").click()
        page.wait_for_timeout(300)
        s = identity()
        val = num_after(s, "Residuum a3 - a3closed = ")
        check("preset phi: residual still ~0 (identity holds for all F)",
              val is not None and abs(val) < 1e-9, val)
        check("preset phi: F shown as 2−φ approximation",
              abs((num_after(s, "F = ") or 0) - (2 - (1 + math.sqrt(5)) / 2)) < 1e-9,
              num_after(s, "F = "))

        # --- preset zero (q=0): all slots vanish ---
        # preset-zero sets ONLY q=0 (F would still hold the phi preset value),
        # so reset to default first to make the reference well-defined.
        page.locator("#preset-default").click()
        page.wait_for_timeout(200)
        page.locator("#preset-zero").click()
        page.wait_for_timeout(300)
        s, x = check_labs(2, 3, 1, 0, "preset zero (q=0)")
        check("preset zero: all slots 0",
              "a1 = -r^2*q/2 = 0.000000000000" in s and "\n  a3 = 0.000000000000" in s
              and "\n  a3closed = 0.000000000000" in s
              and "Residuum a3 - a3closed = 0.000000000000" in s, s[:300])

        # --- back to default, then free slider change r=1 ---
        page.locator("#preset-default").click()
        page.wait_for_timeout(300)
        set_range(page, "#r", 1)
        page.wait_for_timeout(300)
        s, x = check_labs(1, 3, 1, 4, "free slider r=1")
        ref = ref_slots(1, 3, 1, 4)
        check("slider r=1: a3 matches exact reference",
              close(num_after(s, "\n  a3 = "), ref["a3"], rel=1e-9)
              and close(num_after(s, "Residuum a3 - a3closed = "), 0, rel=0, absol=1e-9),
              {"a3": str(ref["a3"])})

        # --- second parameter set via sliders: r=1,p=2,F=3,q=5 ---
        set_range(page, "#r", 1)
        set_range(page, "#p", 2)
        set_range(page, "#F", 3)
        set_range(page, "#q", 5)
        page.wait_for_timeout(300)
        s, x = check_labs(1, 2, 3, 5, "second set (1,2,3,5)")
        check("second set: a3=-5, a3closed=-5 exact",
              "\n  a3 = -5.000000000000" in s and "\n  a3closed = -5.000000000000" in s
              and "Residuum a3 - a3closed = 0.000000000000" in s, s[:300])

        # --- proof player (controls owned by proof-page.js) ---
        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(1500)
        check("player starts at step one", "Schritt 1/4" in page.locator("#step-count").inner_text())
        check("step 1: sync note names step 1",
              "Schritt 1" in page.locator("#sync-note").inner_text())
        check("step 1: default preset applied (a3=8)",
              "\n  a3 = 8.000000000000" in identity())
        page.locator("#next").click()
        page.wait_for_timeout(200)
        check("player advances to step 2 (simp only)",
              "Schritt 2/4" in page.locator("#step-count").inner_text()
              and "Schritt 2" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        page.wait_for_timeout(200)
        check("player reaches step 3 with second parameter set (a3=-5)",
              "Schritt 3/4" in page.locator("#step-count").inner_text()
              and "\n  a3 = -5.000000000000" in identity()
              and "\n  a3closed = -5.000000000000" in identity(), identity()[:300])
        page.locator("#next").click()
        page.wait_for_timeout(200)
        check("player reaches step 4 (back to default preset, a3=8)",
              "Schritt 4/4" in page.locator("#step-count").inner_text()
              and "\n  a3 = 8.000000000000" in identity())
        page.locator("#prev").click()
        page.wait_for_timeout(200)
        check("player moves backwards", "Schritt 3/4" in page.locator("#step-count").inner_text())
        # manual parameter protection: change r manually, navigate away and back
        page.locator("#next").click()
        page.wait_for_timeout(200)
        set_range(page, "#r", 5)
        page.wait_for_timeout(200)
        page.locator("#prev").click()
        page.wait_for_timeout(200)
        page.locator("#next").click()
        page.wait_for_timeout(200)
        check("manual r is not overwritten by player preset",
              close(num_after(identity(), "Parameter: r = "), 5, rel=0, absol=1e-12),
              identity()[:120])
        check("manual note shown", "Manuelle Parameter" in page.locator("#sync-note").inner_text())
        page.locator("#reset").click()
        page.wait_for_timeout(300)
        check("player reset works", "Schritt 1/4" in page.locator("#step-count").inner_text())
        check("reset restores default preset (r=2, a3=8)",
              close(num_after(identity(), "Parameter: r = "), 2, rel=0, absol=1e-12)
              and "\n  a3 = 8.000000000000" in identity(), identity()[:200])
        # step slider jumps to an arbitrary step
        set_range(page, "#step-slider", 2)
        page.wait_for_timeout(200)
        check("step slider jumps to step 3", "Schritt 3/4" in page.locator("#step-count").inner_text())
        # keyboard control
        page.locator("#proof-player").focus()
        page.keyboard.press("ArrowRight")
        page.wait_for_timeout(200)
        check("keyboard ArrowRight advances", "Schritt 4/4" in page.locator("#step-count").inner_text())
        page.keyboard.press("ArrowLeft")
        page.wait_for_timeout(200)
        check("keyboard ArrowLeft goes back", "Schritt 3/4" in page.locator("#step-count").inner_text())

        page.locator("#preset-default").click()
        page.wait_for_timeout(300)
        page.locator("#explorer-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "totderiv-a3-eq-closed-3195a7bc-eigen-ssz-explorer-desktop.png"), full_page=False)
        report["screenshots"].append("totderiv-a3-eq-closed-3195a7bc-eigen-ssz-explorer-desktop.png")
        page.locator("#expansion-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "totderiv-a3-eq-closed-3195a7bc-eigen-ssz-expansion-desktop.png"), full_page=False)
        report["screenshots"].append("totderiv-a3-eq-closed-3195a7bc-eigen-ssz-expansion-desktop.png")
        page.locator("#version-status").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "totderiv-a3-eq-closed-3195a7bc-eigen-ssz-version-status-desktop.png"), full_page=False)
        report["screenshots"].append("totderiv-a3-eq-closed-3195a7bc-eigen-ssz-version-status-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#preset-zero").click()
        mobile.wait_for_timeout(300)
        check("mobile preset updates mathematics",
              "\n  a3 = 0.000000000000" in mobile.locator("#identity-calc").inner_text(),
              mobile.locator("#identity-calc").inner_text()[:200])
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "totderiv-a3-eq-closed-3195a7bc-eigen-ssz-mobile.png"), full_page=False)
        report["screenshots"].append("totderiv-a3-eq-closed-3195a7bc-eigen-ssz-mobile.png")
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
