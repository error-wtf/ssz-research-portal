#!/usr/bin/env python3
"""Browser and independent mathematics checks for the TotDeriv.a3 page of the
3195a7bc file version (unit a3-e924cab95c, eigen/ssz indexing).

Usage: python3 scripts/qa_totderiv_a3_3195a7bc_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently with exact rational arithmetic
(Fraction): the slot mathematics (a1 = -r^2*q/2, a4 = F*q/2,
a3 = -p*a1/2 - r*a4 = Term1 + Term2, a3closed = q*(p*r^2/4 - r*F/2),
full expansion p*r^2*q/4 - r*F*q/2) and the derivative lab (concrete
instance D = d/dx with linear slot functions r(x)=r0+r1*x etc.;
Weg A = product-rule chain of deriv_a3_prule with D(a1), D(a4) from the
helper lemmas; Weg B = closed form of deriv_a3closed_explicit) are
re-implemented from the Lean definitions, not imported from the page JS.
Static checks verify the kernel record (kind='def'!), the curation record
hashes, the byte-exact COMPLETE embedded Lean source (full module comment
and #print tail included), the honest version status (the 3195a7bc whole
file does NOT compile; no compile/replay success may be claimed for it) and
the absence of soft hyphens / absolute local paths / cyrillic / CJK.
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
NAME = "TotDeriv.a3"
MODULE = "E067B2A3Derivative"
PAGE_REL = "proofs/totderiv-a3-3195a7bc.html"
SOURCE_REL = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
SOURCE_SHA = "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a"
CURATION_REL = "data/proof-atlas/curation/a3-e924cab95c.json"
ELAB_TYPE = "Real → Real → Real → Real → Real"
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


def ref_deriv(r0, p0, F0, q0, r1, p1, F1, q1, x0):
    r0, p0, F0, q0, r1, p1, F1, q1, x0 = map(Fr, (r0, p0, F0, q0, r1, p1, F1, q1, x0))
    r, p, F, q = r0 + r1 * x0, p0 + p1 * x0, F0 + F1 * x0, q0 + q1 * x0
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

    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/totderiv_a3.jsonl").read_text(encoding="utf-8").splitlines()
    records = [json.loads(line) for line in kernel_lines if line.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module", record.get("module") == MODULE, record.get("module"))
    check("kernel kind is def (noncomputable def stays def)",
          record.get("kind") == "def", record.get("kind"))
    check("exact elaborated type", record.get("elaboratedType") == ELAB_TYPE,
          record.get("elaboratedType"))
    check("typeDeps [Real]", record.get("typeDeps") == ["Real"], record.get("typeDeps"))
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
          record.get("axioms"))
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("proof deps contain a1/a4/a1._proof_1",
          all(dep in record.get("proofDeps", []) for dep in
              ["TotDeriv.a1", "TotDeriv.a4", "TotDeriv.a1._proof_1"]),
          record.get("proofDeps"))

    curation = json.loads((ROOT / CURATION_REL).read_text(encoding="utf-8"))
    check("curation id and fullName", curation.get("id") == "a3-e924cab95c"
          and curation.get("fullName") == NAME)
    check("curation sourceHash prefix", curation.get("sourceHash") == "3195a7bce959c8f5"
          and curation.get("fullSourceSha256") == SOURCE_SHA)
    check("curation kernelEvidence sha matches file",
          curation["kernelEvidence"]["sha256"] == sha(ROOT / curation["kernelEvidence"]["path"]))
    check("curation replayEvidence sha matches file",
          curation["replayEvidence"]["sha256"] == sha(ROOT / curation["replayEvidence"]["path"]))
    for field in ["compileAttemptLog", "minimalExcerptCompileLog", "excerptKernelExportLog",
                  "excerptAxiomProbeLog", "strictReplayExcerpt", "statementComparisonEntry",
                  "statementComparisonCheckLog"]:
        entry = curation["replayEvidence"][field]
        check(f"curation {field} sha matches file",
              entry["sha256"] == sha(ROOT / entry["path"]), entry["path"])
    check("curation detailPage/proofPlayer/visualization anchors",
          curation["detailPage"] == {"path": PAGE_REL, "anchor": "theorem-detail"}
          and curation["proofPlayer"] == {"path": PAGE_REL, "anchor": "proof-player"}
          and curation["visualization"] == {"path": PAGE_REL, "anchor": "visualization"})
    check("curation derivation is a nonempty list of strings",
          isinstance(curation.get("derivation"), list) and len(curation["derivation"]) >= 7
          and all(isinstance(s, str) and s.strip() for s in curation["derivation"]))
    check("curation explanation present", isinstance(curation.get("explanation"), str)
          and len(curation["explanation"]) > 500)
    check("curation kernelEvidence note present (ehrliche versionsunabhaengige Annotation)",
          isinstance(curation["kernelEvidence"].get("note"), str)
          and len(curation["kernelEvidence"]["note"]) > 100
          and "NICHT auf einem Compile" in curation["kernelEvidence"]["note"])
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
                   'id="deriv-panel"', 'id="proof-player"', 'id="lean-proof"',
                   'id="review-status"', 'id="slot-calc"', 'id="expansion-calc"',
                   'id="deriv-calc"', 'id="sync-note"']:
        check("anchor present: " + anchor, anchor in page_text)
    check("review link present",
          "../data/proof-atlas/review/totderiv-a3-3195a7bc-eigen-ssz.md" in page_text)
    check("sister page link present (korrektur version)", 'href="totderiv-a3.html"' in page_text)
    check("compile-probe link present",
          "../data/proof-atlas/evidence/a3_derivative_projekte_compileprobe_91657a9/probe.json" in page_text)
    check("evidence receipt link present",
          "../data/proof-atlas/evidence/a3_totderiv_3195a7bc_91657a9/receipt.json" in page_text)
    check("six individually authored steps", page_text.count('<article class="step') == 6,
          page_text.count('<article class="step'))
    snippets = [
        "noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q",
        "noncomputable def a3closed (r p F q : ℝ) : ℝ := q * (p * r ^ 2 / 4 - r * F / 2)",
        "theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by",
        "  simp only [a3, a1, a4, a3closed]",
        "structure TotDeriv where",
        "theorem sq (T : TotDeriv) (x : ℝ) : T.D (x ^ 2) = 2 * x * T.D x := by",
        "theorem deriv_a3_prule (T : TotDeriv) (r p F q : ℝ) :",
        "theorem deriv_a3_eq_closed (T : TotDeriv) (r p F q : ℝ) :",
        "  have h := a3_eq_closed r p F q",
        "  rw [← h]",
        "theorem deriv_forms_consistent (T : TotDeriv) (r p F q : ℝ) :",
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
          "\\frac" in latex_block and "\\qquad" in latex_block and "\\boxed" in latex_block)

    # Honest version status: the page must document the compile failure and
    # must not claim any compile/replay success for the 3195a7bc version.
    check("page documents the 9 compile errors of this version",
          "9 Fehler" in page_text and "78, 80, 88, 116, 128, 131, 151, 168, 186" in page_text)
    check("page states VORLAGE_GEPRUEFT (not STRENG_NANODA) for this version",
          "VORLAGE_GEPRUEFT" in page_text)
    check("page states STRENG_NANODA only bound to the korrektur version",
          page_text.count("STRENG_NANODA") >= 1
          and "7d005c89" in page_text)
    # No sentence may claim a successful compile of THIS file version: every
    # occurrence of "kompiliert" near "3195a7bc" must be negated. Simple
    # heuristic: the badge and version table carry the negation.
    check("badge marks whole file as not compiling",
          "GESAMTDATEI KOMPILIERT NICHT" in page_text)
    check("page states sorryAx explicitly for the three defective proofs",
          "sorryAx" in page_text and "deriv_a3_prule" in page_text
          and "unbewiesene" in page_text)
    check("lab output line labels adapted to this version (a3=101, a3closed=102)",
          "(Definition, Zeile 101)" in page_text
          and "+fmt(s.a3c)+'   (Zeile 102)" in page_text
          and "(Definition, Zeile 100)" not in page_text)
    check("record comparison convention documented (deep-JSON, not byte-wise)",
          "deep-JSON" in page_text and "nicht byte-weise" in page_text)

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
        check("six steps render", page.locator(".step").count() == 6, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page shows kernel kind def annotation", 'Kind <code>def</code>' in page_text or "Kind" in body)
        check("page badge marks version status", "GESAMTDATEI KOMPILIERT NICHT" in body)
        check("page documents name collision transparently", "Namenskollision" in body)
        check("page states browser values are approximations",
              "Gleitkomma-Approximationen" in body)
        check("page states strict replay status VORLAGE_GEPRUEFT", "VORLAGE_GEPRUEFT" in body)

        def slot():
            return page.locator("#slot-calc").inner_text()

        def expansion():
            return page.locator("#expansion-calc").inner_text()

        def deriv():
            return page.locator("#deriv-calc").inner_text()

        def check_labs(r, p, F, q, r1, p1, F1, q1, x0, label):
            """Compare all three lab panels against the independent reference."""
            sref = ref_slots(r, p, F, q)
            dref = ref_deriv(r, p, F, q, r1, p1, F1, q1, x0)
            s = slot()
            for marker, key in [("a1 = ", "a1"), ("a4 = ", "a4"), ("a3 = ", "a3"),
                                ("a3closed = ", "a3c"), ("residual = ", "resid")]:
                val = num_after(s, marker)
                check(f"{label}: slot {key} matches reference",
                      close(val, sref[key], rel=1e-9),
                      {"browser": val, "ref": str(sref[key])})
            x = expansion()
            for marker, key in [("Term1 = −p·a1/2 = ", "t1"), ("Term2 = −r·a4   = ", "t2"),
                                ("a3 = Term1 + Term2 = ", "a3"),
                                ("a3closed = q·(p·r²/4 − r·F/2) = ", "a3c"),
                                ("Residuum a3 − a3closed = ", "resid"),
                                ("Residuum expandiert − a3closed = ", "resid2")]:
                val = num_after(x, marker)
                check(f"{label}: expansion {key} matches reference",
                      close(val, sref[key], rel=1e-9),
                      {"browser": val, "ref": str(sref[key])})
            val = num_after(x, "p·r²·q/4 − r·F·q/2 = ")
            check(f"{label}: expansion e1 matches reference", close(val, sref["e1"], rel=1e-9),
                  {"browser": val, "ref": str(sref["e1"])})
            d = deriv()
            for marker, key in [("D_a1 = ", "D_a1"), ("D_a4 = ", "D_a4"),
                                ("deriv_wegA = ", "wegA"), ("deriv_wegB = ", "wegB"),
                                ("deriv_diff = ", "diff")]:
                val = num_after(d, marker)
                check(f"{label}: deriv {key} matches reference",
                      close(val, dref[key], rel=1e-9),
                      {"browser": val, "ref": str(dref[key])})
            check(f"{label}: deriv diff is zero", close(dref["diff"], 0, rel=0, absol=1e-12))
            return s, x, d

        # --- default (r=2,p=3,F=1,q=4; deriv r1=1,p1=2,F1=-1,q1=3,x0=1) ---
        s, x, d = check_labs(2, 3, 1, 4, 1, 2, -1, 3, 1, "default")
        check("default: exact values a1=-8, a4=2, a3=8, a3closed=8, residual=0",
              "a1 = -8.000000000000" in s and "a4 = 2.000000000000" in s
              and "a3 = 8.000000000000" in s and "a3closed = 8.000000000000" in s
              and "residual = 0.000000000000" in s, s[:400])
        check("default: expansion Term1=12, Term2=-4, a3=8",
              "Term1 = −p·a1/2 = 12.000000000000" in x
              and "Term2 = −r·a4   = -4.000000000000" in x
              and "a3 = Term1 + Term2 = 8.000000000000" in x, x[:400])
        check("default: deriv wegA=wegB=513/4=128.25, diff=0, D_a1=-69/2, D_a4=-7/2",
              "deriv_wegA = 128.250000000000" in d and "deriv_wegB = 128.250000000000" in d
              and "deriv_diff = 0.000000000000" in d
              and "D_a1 = -34.500000000000" in d and "D_a4 = -3.500000000000" in d, d[:500])

        # --- preset phi (F = 2−φ, irrational): residual must stay ~0 ---
        page.locator("#preset-phi").click()
        page.wait_for_timeout(300)
        s = slot()
        val = num_after(s, "residual = ")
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
        s, x, d = check_labs(2, 3, 1, 0, 1, 2, -1, 3, 1, "preset zero (q=0)")
        check("preset zero: all slots 0",
              "a1 = 0.000000000000" in s and "a3 = 0.000000000000" in s
              and "a3closed = 0.000000000000" in s and "residual = 0.000000000000" in s, s[:300])

        # --- back to default, then free slider change r=1 ---
        page.locator("#preset-default").click()
        page.wait_for_timeout(300)
        set_range(page, "#r", 1)
        page.wait_for_timeout(300)
        s, x, d = check_labs(1, 3, 1, 4, 1, 2, -1, 3, 1, "free slider r=1")
        ref = ref_slots(1, 3, 1, 4)
        check("slider r=1: a3 matches exact reference",
              close(num_after(s, "a3 = "), ref["a3"], rel=1e-9)
              and close(num_after(s, "residual = "), 0, rel=0, absol=1e-9),
              {"a3": str(ref["a3"])})

        # --- second parameter set via sliders: r=1,p=2,F=3,q=5 ---
        set_range(page, "#r", 1)
        set_range(page, "#p", 2)
        set_range(page, "#F", 3)
        set_range(page, "#q", 5)
        page.wait_for_timeout(300)
        s, x, d = check_labs(1, 2, 3, 5, 1, 2, -1, 3, 1, "second set (1,2,3,5)")
        check("second set: a3=-5, a3closed=-5 exact",
              "a3 = -5.000000000000" in s and "a3closed = -5.000000000000" in s
              and "residual = 0.000000000000" in s, s[:300])

        # --- deriv lab: x0=0 reference ---
        page.locator("#preset-default").click()
        page.locator("#preset-deriv").click()
        page.wait_for_timeout(300)
        set_range(page, "#x0", 0)
        page.wait_for_timeout(300)
        d = deriv()
        ref = ref_deriv(2, 3, 1, 4, 1, 2, -1, 3, 0)
        check("deriv x0=0: wegA=wegB=28 exact, diff=0",
              close(num_after(d, "deriv_wegA = "), ref["wegA"], rel=1e-9)
              and close(num_after(d, "deriv_wegB = "), ref["wegB"], rel=1e-9)
              and "deriv_diff = 0.000000000000" in d,
              {"wegA": str(ref["wegA"]), "browser": d[:300]})
        check("deriv x0=0: exact string 28.000000000000",
              "deriv_wegA = 28.000000000000" in d and "deriv_wegB = 28.000000000000" in d, d[:300])

        # --- proof player ---
        page.reload(wait_until="domcontentloaded")
        page.wait_for_timeout(1500)
        check("player starts at step one", "Schritt 1/6" in page.locator("#step-count").inner_text())
        check("step 1: sync note names a3",
              "a3" in page.locator("#sync-note").inner_text())
        check("step 1: default preset applied (a3=8)",
              "a3 = 8.000000000000" in slot())
        page.locator("#next").click()
        check("player advances to step 2 (ring identity)",
              "Schritt 2/6" in page.locator("#step-count").inner_text()
              and "a3_eq_closed" in page.locator("#sync-note").inner_text())
        page.locator("#next").click()
        check("player reaches step 3 with q-only deriv preset (wegA=12)",
              "Schritt 3/6" in page.locator("#step-count").inner_text()
              and "deriv_wegA = 12.000000000000" in deriv()
              and "deriv_wegB = 12.000000000000" in deriv(), deriv()[:400])
        page.locator("#next").click()
        check("player reaches step 4 (Weg A, deriv default 128.25)",
              "Schritt 4/6" in page.locator("#step-count").inner_text()
              and "deriv_wegA = 128.250000000000" in deriv())
        page.locator("#next").click()
        check("player reaches step 5 (Weg A ≡ Weg C)",
              "Schritt 5/6" in page.locator("#step-count").inner_text())
        page.locator("#next").click()
        check("player reaches step 6 (Weg B + Konsistenz)",
              "Schritt 6/6" in page.locator("#step-count").inner_text()
              and "deriv_diff = 0.000000000000" in deriv())
        page.locator("#prev").click()
        check("player moves backwards", "Schritt 5/6" in page.locator("#step-count").inner_text())
        # manual parameter protection: at step 6 change r manually, navigate away and back
        page.locator("#next").click()
        set_range(page, "#r", 5)
        page.wait_for_timeout(200)
        page.locator("#prev").click()
        page.locator("#next").click()
        check("manual r is not overwritten by player preset",
              close(num_after(slot(), "r = "), 5, rel=0, absol=1e-12), slot()[:120])
        check("manual note shown", "Manuelle Parameter" in page.locator("#sync-note").inner_text())
        page.locator("#reset").click()
        page.wait_for_timeout(200)
        check("player reset works", "Schritt 1/6" in page.locator("#step-count").inner_text())
        check("reset restores default preset (r=2, a3=8)",
              close(num_after(slot(), "r = "), 2, rel=0, absol=1e-12)
              and "a3 = 8.000000000000" in slot(), slot()[:200])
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
        page.locator("#preset-deriv").click()
        page.wait_for_timeout(300)
        page.locator("#explorer-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "totderiv-a3-3195a7bc-explorer-desktop.png"), full_page=False)
        report["screenshots"].append("totderiv-a3-3195a7bc-explorer-desktop.png")
        page.locator("#expansion-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "totderiv-a3-3195a7bc-expansion-desktop.png"), full_page=False)
        report["screenshots"].append("totderiv-a3-3195a7bc-expansion-desktop.png")
        page.locator("#deriv-panel").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "totderiv-a3-3195a7bc-deriv-desktop.png"), full_page=False)
        report["screenshots"].append("totderiv-a3-3195a7bc-deriv-desktop.png")
        page.locator("#version-status").scroll_into_view_if_needed()
        page.screenshot(path=str(out / "totderiv-a3-3195a7bc-version-status-desktop.png"), full_page=False)
        report["screenshots"].append("totderiv-a3-3195a7bc-version-status-desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True, has_touch=True)
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= 390 and dims["inner"] <= 390, dims)
        mobile.locator("#preset-zero").click()
        mobile.wait_for_timeout(300)
        check("mobile preset updates mathematics",
              "a3 = 0.000000000000" in mobile.locator("#slot-calc").inner_text(),
              mobile.locator("#slot-calc").inner_text()[:200])
        mobile.locator("#visualization").scroll_into_view_if_needed()
        mobile.screenshot(path=str(out / "totderiv-a3-3195a7bc-mobile.png"), full_page=False)
        report["screenshots"].append("totderiv-a3-3195a7bc-mobile.png")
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
