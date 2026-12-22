"""Browser and independent mathematics checks for the SHARED TotDeriv.a3closed page
(proofs/totderiv-a3closed.html, unchanged) for the projekte attachment unit
a3closed-48a02cfd15 (projekte/mathverify/... byte-identical with eigen/ssz,
curation record a3closed-48a02cfd15.json, shared evidence with a3closed-1122fca9d3).

Usage: python3 scripts/qa_totderiv_a3closed_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently with exact rational arithmetic
(Fraction): the slot mathematics (a1 = -r^2*q/2, a4 = F*q/2,
a3 = -p*a1/2 - r*a4, a3closed = q*(p*r^2/4 - r*F/2), full expansion
p*r^2*q/4 - r*F*q/2) is re-implemented from the Lean definitions, not
imported from the page JS. Static checks verify the kernel record
(kind='def'!), the curation record hashes (including every per-file
evidence entry), the byte-exact COMPLETE embedded Lean source, the LaTeX
block integrity, the honest version status (the 3195a7bc whole file does
NOT compile; no compile/replay success may be claimed for it; the three
derivative theorems are sorryAx-admitted in this version while
a3_eq_closed is intact) and the absence of soft hyphens / absolute local
paths / cyrillic / CJK. Browser checks verify the explorer mathematics
against the independent reference (dyadic slider values => residual
exactly 0), the SVG labs, the proof player synchronisation and a mobile
viewport.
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
NAME = "TotDeriv.a3closed"
MODULE = "E067B2A3Derivative"
PAGE_REL = "proofs/totderiv-a3closed.html"
SOURCE_REL = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
SOURCE_SHA = "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a"
CURATION_REL = "data/proof-atlas/curation/a3closed-48a02cfd15.json"
SISTER_REL = "data/proof-atlas/curation/a3closed-1122fca9d3.json"
PROJEKT_REL = "projekte/mathverify/Mathverify/E067B2A3Derivative.lean"
EIGEN_REL = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
REVIEW_REL = "data/proof-atlas/review/totderiv-a3closed-projekte.md"
ELAB_TYPE = "Real → Real → Real → Real → Real"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def ref_slots(r, p, F, q):
    r, p, F, q = Fr(r), Fr(p), Fr(F), Fr(q)
    a1 = -r * r * q / 2
    a4 = F * q / 2
    a3 = -p * a1 / 2 - r * a4
    t1 = p * r * r / 4
    t2 = r * F / 2
    kl = t1 - t2
    a3c = q * kl
    e1 = p * r * r * q / 4
    e2 = r * F * q / 2
    return {"a1": a1, "a4": a4, "a3": a3, "t1": t1, "t2": t2, "kl": kl,
            "a3c": a3c, "e1": e1, "e2": e2, "expanded": e1 - e2,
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

    kernel_lines = (ROOT / "data/proof-atlas/kernel-exports/totderiv_a3closed.jsonl").read_text(encoding="utf-8").splitlines()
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
    check("proof deps contain the two OfNat helper lemmas",
          all(dep in record.get("proofDeps", []) for dep in
              ["TotDeriv.a3closed._proof_1", "TotDeriv.a1._proof_1"]),
          record.get("proofDeps"))
    check("proof deps contain no fachliche Slot-Abhaengigkeit (a1/a4/a3 als Wert)",
          not any(dep in record.get("proofDeps", []) for dep in
                  ["TotDeriv.a1", "TotDeriv.a4", "TotDeriv.a3"]),
          record.get("proofDeps"))

    curation = json.loads((ROOT / CURATION_REL).read_text(encoding="utf-8"))
    check("curation id and fullName", curation.get("id") == "a3closed-48a02cfd15"
          and curation.get("fullName") == NAME)
    check("curation sourceHash prefix", curation.get("sourceHash") == "3195a7bce959c8f5"
          and curation.get("fullSourceSha256") == SOURCE_SHA)
    check("curation sourceCommit", curation.get("sourceCommit")
          == "b5b44c41028742449ac9ce5bdf80b3219718f2b6")
    check("curation kernelEvidence sha matches file",
          curation["kernelEvidence"]["sha256"] == sha(ROOT / curation["kernelEvidence"]["path"]))
    check("curation replayEvidence sha matches file",
          curation["replayEvidence"]["sha256"] == sha(ROOT / curation["replayEvidence"]["path"]))
    for field in ["compileAttemptLog", "minimalExcerptCompileLog", "excerptKernelExportLog",
                  "excerptAxiomProbeLog", "korrekturCompileLog", "korrekturKernelExportLog",
                  "korrekturAxiomProbeLog", "strictReplayExcerpt", "statementComparisonEntry",
                  "statementComparisonCheckLog"]:
        entry = curation["replayEvidence"][field]
        check(f"curation {field} sha matches file",
              entry["sha256"] == sha(ROOT / entry["path"]), entry["path"])
    check("curation detailPage/proofPlayer/visualization anchors",
          curation["detailPage"] == {"path": PAGE_REL, "anchor": "theorem-detail"}
          and curation["proofPlayer"] == {"path": PAGE_REL, "anchor": "proof-player"}
          and curation["visualization"] == {"path": PAGE_REL, "anchor": "visualization"})
    check("curation derivation is a nonempty list of strings",
          isinstance(curation.get("derivation"), list) and len(curation["derivation"]) >= 6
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
    check("curation review block complete",
          curation.get("review", {}).get("status") == "verified"
          and isinstance(curation.get("review", {}).get("reviewer"), str)
          and curation["review"].get("evidence") == REVIEW_REL)
    check("curation publicEvidence still null pre-deployment", curation.get("publicEvidence") is None)
    check("receipt has no self-referential self-hash",
          "receiptSha256" not in json.loads(
              (ROOT / curation["replayEvidence"]["path"]).read_text(encoding="utf-8"))
          .get("evidenceFiles", {}))
    receipt = json.loads((ROOT / curation["replayEvidence"]["path"]).read_text(encoding="utf-8"))
    check("receipt asserts excerptRecordEqualsKorrekturRecord",
          receipt["korrekturCrossCheck"]["excerptRecordEqualsKorrekturRecord"] is True)
    check("receipt documents 9 expected error lines",
          receipt["freshCompileAttempt"]["errorLineNumbers"]
          == [78, 80, 88, 116, 128, 131, 151, 168, 186]
          and receipt["freshCompileAttempt"]["exitCode"] == 1)
    check("receipt minimal excerpt exit 0",
          receipt["minimalExcerpt"]["exitCode"] == 0)
    check("receipt korrektur fresh compile exit 0",
          receipt["korrekturCrossCheck"]["freshCompile"]["exitCode"] == 0)

    page_text = (ROOT / PAGE_REL).read_text(encoding="utf-8")
    # --- Anhaengungs-spezifische Checks (projekte-Item, geteilte Seite) ---
    check("sharedPageNote vorhanden und referenziert Schwester",
          isinstance(curation.get("sharedPageNote"), str)
          and "a3closed-1122fca9d3" in curation["sharedPageNote"]
          and "byte-identisch" in curation["sharedPageNote"])
    sister = json.loads((ROOT / SISTER_REL).read_text(encoding="utf-8"))
    check("Schwester-publicEvidence weiter gueltig (Seite unveraendert)",
          sister["publicEvidence"]["contentSha256"] == sha(ROOT / PAGE_REL))
    projekt_bytes = (ROOT.parent / "beweise-repo" / PROJEKT_REL).read_bytes()
    eigen_bytes = (ROOT.parent / "beweise-repo" / EIGEN_REL).read_bytes()
    check("cmp projekte == eigen/ssz (frisch)", projekt_bytes == eigen_bytes)
    check("projekte-Datei SHA == Pin", sha(ROOT.parent / "beweise-repo" / PROJEKT_REL) == SOURCE_SHA)
    check("Seite dokumentiert projekte-Pfad und dieses Item",
          PROJEKT_REL in page_text and "a3closed-48a02cfd15" in page_text)
    check("Seite unveraendert (Shared-Page-Hash)",
          sha(ROOT / PAGE_REL) == "2ca2f098936f876ccf041f816baa39f4ca4e952761d8d5c48fc7ab7e819e636b")
    check("eigener Review-Doc existiert (Record review.evidence)",
          (ROOT / REVIEW_REL).is_file(), REVIEW_REL)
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
                   'id="visualization"', 'id="explorer-panel"', 'id="curve-panel"',
                   'id="proof-player"', 'id="lean-proof"', 'id="slot-calc"',
                   'id="terms-svg"', 'id="curve-svg"', 'id="step-calc"', 'id="copy-proof"']:
        check("anchor present: " + anchor, anchor in page_text)
    check("review link present (Seite verlinkt Schwester-Review-Doc)",
          "../data/proof-atlas/review/totderiv-a3closed.md" in page_text)
    check("eigener Review-Doc existiert (Record review.evidence)",
          (ROOT / REVIEW_REL).is_file(), REVIEW_REL)
    check("sister page links present",
          'href="totderiv-a3-3195a7bc.html"' in page_text and 'href="totderiv-a3.html"' in page_text)
    check("evidence receipt link present",
          "../data/proof-atlas/evidence/a3closed_eigenssz_3195a7bc_b5b44c4/receipt.json" in page_text)
    check("pinned export link present",
          "../data/proof-atlas/kernel-exports/totderiv_a3closed.jsonl" in page_text)
    check("six individually authored steps", page_text.count('<article class="step') == 6,
          page_text.count('<article class="step'))
    snippets = [
        "noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2",
        "noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2",
        "noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q",
        "noncomputable def a3closed (r p F q : ℝ) : ℝ := q * (p * r ^ 2 / 4 - r * F / 2)",
        "theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by",
        "  simp only [a3, a1, a4, a3closed]",
        "  ring",
        "structure TotDeriv where",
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
    check("LaTeX block states the closed form",
          "a_3^{\\mathrm{closed}}" in latex_block)

    # Honest version status: the page must document the compile failure and
    # must not claim any compile/replay success for the 3195a7bc version.
    check("page documents the 9 compile errors of this version",
          "9 Fehler" in page_text and "78, 80, 88, 116, 128, 131, 151, 168, 186" in page_text)
    check("page states VORLAGE_GEPRUEFT (not STRENG_NANODA) for this version",
          "VORLAGE_GEPRUEFT" in page_text)
    check("page states STRENG_NANODA only bound to the korrektur version",
          page_text.count("STRENG_NANODA") >= 1 and "7d005c89" in page_text)
    check("badge marks whole file as not compiling",
          "GESAMTDATEI KOMPILIERT NICHT" in page_text)
    check("page states sorryAx explicitly for the three defective proofs",
          "sorryAx" in page_text and "deriv_a3_prule" in page_text
          and "unbewiesene" in page_text)
    check("page states a3_eq_closed intact in this version",
          "a3_eq_closed" in page_text and "intakt" in page_text)
    check("page documents name collision transparently",
          "Namenskollision" in page_text and "a3closed-48a02cfd15" in page_text
          and "a3closed-fada94f6f5" in page_text)
    check("page documents the ._proof_1 helper-lemma explanation",
          "._proof_1" in page_text and "AtLeastTwo" in page_text
          and "keine fachliche Abhängigkeit von a1" in page_text)
    check("page documents dyadic exactness of the residual",
          "dyadisch" in page_text and "exakt 0" in page_text)
    check("record comparison convention documented (deep-JSON)",
          "deep-JSON" in page_text)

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
        check("page badge marks version status", "GESAMTDATEI KOMPILIERT NICHT" in body)
        check("page documents name collision transparently", "Namenskollision" in body)
        check("page states strict replay status VORLAGE_GEPRUEFT", "VORLAGE_GEPRUEFT" in body)
        check("page states dyadic exactness", "dyadisch" in body)

        def slot():
            return page.locator("#slot-calc").inner_text()

        def stepcalc():
            return page.locator("#step-calc").inner_text()

        def check_lab(r, p, F, q, label):
            """Compare the explorer panel against the independent reference."""
            set_range(page, "#r", r)
            set_range(page, "#p", p)
            set_range(page, "#F", F)
            set_range(page, "#q", q)
            page.wait_for_timeout(120)
            ref = ref_slots(r, p, F, q)
            text = slot()
            check(f"{label}: a1 value", close(num_after(text, "a1(r,q) = -r^2*q/2 = "), ref["a1"]),
                  text[:200])
            check(f"{label}: a4 value", close(num_after(text, "a4(F,q) = F*q/2 = "), ref["a4"]))
            check(f"{label}: a3 value", close(num_after(text, "a3(r,p,F,q) = -p*a1/2 - r*a4 = "), ref["a3"]))
            check(f"{label}: term1 value", close(num_after(text, "term1 = p*r^2/4 = "), ref["t1"]))
            check(f"{label}: term2 value", close(num_after(text, "term2 = r*F/2 = "), ref["t2"]))
            check(f"{label}: Klammer value", close(num_after(text, "Klammer = term1 - term2 = "), ref["kl"]))
            check(f"{label}: a3closed value", close(num_after(text, "a3closed = q*Klammer = "), ref["a3c"]))
            resid = num_after(text, "Residuum a3 - a3closed = ")
            check(f"{label}: residual exactly 0 (dyadic)", resid == 0.0 and "exakt 0" in text,
                  f"resid={resid}")
            check(f"{label}: reference identity a3 == a3closed (Fraction)",
                  ref["resid"] == 0 and ref["resid2"] == 0)
            check(f"{label}: reference expansion equals closed form",
                  ref["expanded"] == ref["a3c"])
            # SVG labs rendered
            check(f"{label}: terms svg has 4 bars",
                  page.locator("#terms-svg rect").count() == 4,
                  page.locator("#terms-svg rect").count())
            check(f"{label}: curve svg has 2 paths and 1 marker",
                  page.locator("#curve-svg path").count() == 2
                  and page.locator("#curve-svg circle").count() == 1)
            # step-calc sync at current step
            sc = stepcalc()
            check(f"{label}: step-calc present", len(sc) > 40, sc[:80])

        check_lab(2, 3, 1, 4, "default r=2,p=3,F=1,q=4")
        check_lab(4, 2, 6, 1, "r=4,p=2,F=6,q=1")
        check_lab(1, -2, 3, -4, "vorzeichenmix r=1,p=-2,F=3,q=-4")
        check_lab(0, 5, 7, 3, "r=0")
        check_lab(2, 3, 1, 0, "q=0 degeneriert")
        check_lab(0.25, -0.5, 0.75, 1.25, "dyadische Feinwerte")

        # presets
        page.click("#preset-default")
        page.wait_for_timeout(120)
        check("preset default restores r=2,p=3,F=1,q=4",
              close(num_after(slot(), "a3closed = q*Klammer = "), ref_slots(2, 3, 1, 4)["a3c"]))
        page.click("#preset-q0")
        page.wait_for_timeout(120)
        check("preset q=0 degenerates a3closed to 0",
              num_after(slot(), "a3closed = q*Klammer = ") == 0.0)
        page.click("#preset-mix")
        page.wait_for_timeout(120)
        check("preset vorzeichenmix matches reference",
              close(num_after(slot(), "a3closed = q*Klammer = "), ref_slots(1, -2, 3, -4)["a3c"]))

        # proof player synchronisation
        page.click("#reset")
        page.wait_for_timeout(150)
        check("player reset shows step 1",
              page.locator(".step.active h3").inner_text().startswith("1."),
              page.locator(".step.active h3").inner_text())
        check("step-calc shows Schritt 1", "Schritt 1" in stepcalc(), stepcalc()[:80])
        expected_markers = ["Schritt 1", "Schritt 2", "Schritt 3", "Schritt 4",
                            "Schritt 5", "Schritt 6"]
        for i in range(1, 6):
            page.click("#next")
            page.wait_for_timeout(150)
            active = page.locator(".step.active h3").inner_text()
            check(f"player next -> step {i + 1}", active.startswith(f"{i + 1}."), active)
            check(f"step-calc syncs to Schritt {i + 1}",
                  expected_markers[i] in stepcalc(), stepcalc()[:80])
        check("step-count shows 6/6", "6/6" in page.locator("#step-count").inner_text(),
              page.locator("#step-count").inner_text())
        # step-calc numeric consistency at step 5 (Ring-Normalform) with current values
        page.click("#preset-default")
        page.wait_for_timeout(120)
        page.click("#reset")
        page.wait_for_timeout(150)
        for _ in range(4):
            page.click("#next")
            page.wait_for_timeout(120)
        sc = stepcalc()
        ref = ref_slots(2, 3, 1, 4)
        check("step 5 shows both sides and residual 0",
              "Schritt 5" in sc and close(num_after(sc, "linke Seite a3 = "), ref["a3"])
              and close(num_after(sc, "rechte Seite a3closed = "), ref["a3c"])
              and num_after(sc, "Residuum = ") == 0.0, sc[:200])
        # slider direct selection
        page.locator("#step-slider").evaluate(
            "(el)=>{el.value='2';el.dispatchEvent(new Event('input',{bubbles:true}));}")
        page.wait_for_timeout(150)
        check("step-slider jumps to step 3",
              page.locator(".step.active h3").inner_text().startswith("3."))
        check("step-calc syncs to Schritt 3", "Schritt 3" in stepcalc())
        # keyboard
        page.locator(".proof-player").focus()
        page.keyboard.press("ArrowRight")
        page.wait_for_timeout(150)
        check("keyboard ArrowRight advances to step 4",
              page.locator(".step.active h3").inner_text().startswith("4."))
        page.keyboard.press("ArrowLeft")
        page.wait_for_timeout(150)
        check("keyboard ArrowLeft returns to step 3",
              page.locator(".step.active h3").inner_text().startswith("3."))
        # play/pause
        page.click("#play")
        page.wait_for_timeout(400)
        check("play button toggles to Pause", "Pause" in page.locator("#play").inner_text())
        page.click("#play")
        page.wait_for_timeout(150)
        check("pause button toggles back", "Automatisch" in page.locator("#play").inner_text())
        # copy button present and clickable (clipboard may be unavailable headless)
        page.click("#copy-proof")
        page.wait_for_timeout(200)
        check("copy button gives feedback",
              len(page.locator("#copy-status").inner_text()) > 0)
        page.screenshot(path=str(out / "desktop.png"), full_page=False)
        report["screenshots"].append("desktop.png")

        # mobile viewport
        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1200)
        check("mobile: six steps render", mobile.locator(".step").count() == 6)
        check("mobile: explorer computes",
              "a3closed = q*Klammer = " in mobile.locator("#slot-calc").inner_text())
        check("mobile: curve svg rendered", mobile.locator("#curve-svg path").count() == 2)
        mobile.click("#next")
        mobile.wait_for_timeout(150)
        check("mobile: player advances", mobile.locator(".step.active h3").inner_text().startswith("2."))
        mobile.screenshot(path=str(out / "mobile.png"), full_page=False)
        report["screenshots"].append("mobile.png")

        browser.close()

    _write_report()
    total = len(report["checks"])
    failed = [c for c in report["checks"] if not c["ok"]]
    print(f"QA_CHECKS total={total} failed={len(failed)}"
          f" consoleErrors={len(report['consoleErrors'])}"
          f" pageErrors={len(report['pageErrors'])}"
          f" responseErrors={len(report['responseErrors'])}")
    print("QA_OK" if report["ok"] else "QA_FAILED")
    if not report["ok"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
