#!/usr/bin/env python3
"""QA fuer die GEMEINSAME 3195a7bc-Seite proofs/totderiv-a4.html (Einheit
a4-2ec5c2e4eb projekte + a4-2fa23dbcce eigen/ssz, TotDeriv.a4 aus
projekte/mathverify/Mathverify/E067B2A3Derivative.lean:100, 3195a7bc…).
Excerpt-Ansatz: Gesamtdatei kompiliert nicht (Exit 1, 9 Fehler), Excerpt Exit 0,
Deklarationsbezogener A4-Recordabgleich, versionierte Clean-room-Reproduktion und Acht-Prinzipien-Audit.

Usage: python3 scripts/qa_totderiv_a4_projekte_page.py BASE_URL OUT_DIR
Run as user error. Browser: Playwright/Chromium (CHROMIUM_BIN, default
/usr/bin/chromium, --no-sandbox)."""

import json
import math
import os
import re
import sys
from fractions import Fraction
from pathlib import Path

from playwright.sync_api import sync_playwright
from proof_queue_evidence import integrity_audit_evidence

ROOT = Path(__file__).resolve().parent.parent
PAGE_REL = "proofs/totderiv-a4.html"
PAGE_SHA = "5ac8084a386289e18e8559b94eacafe4849674d186fd7e6ae02feb89a107fa87"
SOURCE_REL = "projekte/mathverify/Mathverify/E067B2A3Derivative.lean"
EIGEN_REL = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
SOURCE_SHA = "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a"
CURATION_REL = "data/proof-atlas/curation/a4-2ec5c2e4eb.json"
RECEIPT_REL = "data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/receipt.json"
REVIEW_REL = "data/proof-atlas/review/totderiv-a4-projekte.md"
KERNEL_REL = "data/proof-atlas/kernel-exports/totderiv_a4.jsonl"
EVIDENCE_DIR = "data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4"
SISTER_2G_REL = "data/proof-atlas/evidence/a3closed_eigenssz_3195a7bc_b5b44c4"
UNIT = "a4-2ec5c2e4eb"
SISTER_EIGEN = "a4-2fa23dbcce"
SISTER_KORREKTUR = "a4-0d6546b1a1"
NAME = "TotDeriv.a4"
SIGNATURE = "noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2"
NUMBER = re.compile(r"-?\d+(?:\.\d+)?")

EVIDENCE_FILES = [
    "whole-file-compile-attempt-E067B2A3Derivative.log",
    "minimal-excerpt-compile-E067B2A3Derivative.log",
    "minimal-excerpt-kernel-export.raw.log",
    "axiom-probe-excerpt-a4.log",
]


def sha(path):
    import hashlib
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def ref_vals(F, q, r, DF, Dq):
    F, q, r, DF, Dq = Fraction(F), Fraction(q), Fraction(r), Fraction(DF), Fraction(Dq)
    a4 = F * q / 2
    Da4 = (DF * q + F * Dq) / 2
    bA3 = -r * a4
    bCl = q * (-r * F / 2)
    return {"a4": a4, "Da4": Da4, "bA3": bA3, "bCl": bCl, "diff": bA3 - bCl}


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
    check("eigen/ssz byte-identisch mit projekte",
          (ROOT.parent / "beweise-repo" / EIGEN_REL).read_bytes() == source_path.read_bytes())
    src_lines = source_path.read_text(encoding="utf-8").splitlines()
    check("source has 197 lines", len(src_lines) == 197, len(src_lines))
    check("signature at line 100", src_lines[99] == SIGNATURE, src_lines[99])
    check("a1 at line 99", src_lines[98] == "noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2")
    check("a3 at line 101", src_lines[100] == "noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q")
    check("a3_eq_closed at line 105",
          src_lines[104] == "theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by")

    pin_lines = (ROOT / KERNEL_REL).read_text(encoding="utf-8").splitlines()
    check("pin format BEGIN/END", pin_lines[0] == "KERNEL_EXPORT_BEGIN"
          and pin_lines[-1].startswith("KERNEL_EXPORT_END"))
    check("exactly one pin record", len([l for l in pin_lines if l.startswith("{")]) == 1)
    record = json.loads([l for l in pin_lines if l.startswith("{")][0])
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module", record.get("module") == "E067B2A3Derivative")
    check("kernel kind is def", record.get("kind") == "def")
    check("exact elaborated type", record.get("elaboratedType") == "Real → Real → Real",
          record.get("elaboratedType"))
    check("typeDeps [Real]", record.get("typeDeps") == ["Real"])
    check("standard axioms only",
          set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"})
    check("public non-internal record",
          record.get("isPrivate") is False and record.get("isInternal") is False)
    check("proof deps contain OfNat helper a1._proof_1",
          "TotDeriv.a1._proof_1" in record.get("proofDeps", []))
    check("proof deps contain no fachliche Slot-Abhaengigkeit",
          not any(d in {"TotDeriv.a1", "TotDeriv.a3", "TotDeriv.a3closed", "TotDeriv.a4"}
                  for d in record.get("proofDeps", [])))

    curation = json.loads((ROOT / CURATION_REL).read_text(encoding="utf-8"))
    check("curation id and fullName", curation.get("id") == UNIT and curation.get("fullName") == NAME)
    check("curation sourceHash prefix", curation.get("sourceHash") == "3195a7bce959c8f5"
          and curation.get("fullSourceSha256") == SOURCE_SHA)
    check("curation sourceCommit", curation.get("sourceCommit")
          == "b5b44c41028742449ac9ce5bdf80b3219718f2b6")
    check("curation headMoveNote present", isinstance(curation.get("headMoveNote"), str)
          and "0fd9dfb" in curation["headMoveNote"])
    check("curation kernelEvidence sha matches file",
          curation["kernelEvidence"]["sha256"] == sha(ROOT / KERNEL_REL))
    check("curation kernelEvidence note has precise record and value-term scope",
          "kein Wertterm-Feld" in curation["kernelEvidence"]["note"]
          and "Keine allgemeine Versionunabhängigkeit" in curation["kernelEvidence"]["note"])
    check("curation replayEvidence sha matches file",
          curation["replayEvidence"]["sha256"] == sha(ROOT / RECEIPT_REL))
    for fname in EVIDENCE_FILES:
        rel = f"{EVIDENCE_DIR}/{fname}"
        entry = next((v for v in curation["replayEvidence"].values()
                      if isinstance(v, dict) and v.get("path") == rel), None)
        check(f"curation evidence entry {fname}", entry is not None
              and entry.get("sha256") == sha(ROOT / rel), rel)
    check("curation crossReference2g present",
          curation["replayEvidence"].get("crossReference2g", {}).get("sha256")
          == sha(ROOT / SISTER_2G_REL / "receipt.json"))
    check("curation detailPage/proofPlayer/visualization anchors",
          curation["detailPage"] == {"path": PAGE_REL, "anchor": "theorem-detail"}
          and curation["proofPlayer"] == {"path": PAGE_REL, "anchor": "proof-player"}
          and curation["visualization"] == {"path": PAGE_REL, "anchor": "visualization"})
    check("curation sharedPageNote references both items and eigen path",
          isinstance(curation.get("sharedPageNote"), str)
          and SISTER_EIGEN in curation["sharedPageNote"]
          and EIGEN_REL in curation["sharedPageNote"]
          and "eigene öffentliche Evidenz" in curation["sharedPageNote"])
    check("curation derivation has four scoped nonempty strings",
          isinstance(curation.get("derivation"), list) and len(curation["derivation"]) == 4
          and all(isinstance(s, str) and s.strip() for s in curation["derivation"]))
    check("curation derivationVerifiedScope excludes product-rule laboratory",
          isinstance(curation.get("derivationVerifiedScope"), str)
          and "Produktregel-Labor" in curation["derivationVerifiedScope"]
          and "nicht Gegenstand" in curation["derivationVerifiedScope"])
    check("curation explanation present", isinstance(curation.get("explanation"), str)
          and curation["explanation"].strip())
    check("curation derivationVerified true", curation.get("derivationVerified") is True)
    check("curation review block complete",
          curation.get("review", {}).get("status") == "verified"
          and curation.get("review", {}).get("schemaVersion") == 2
          and isinstance(curation.get("review", {}).get("reviewer"), str)
          and curation["review"]["reviewer"].strip()
          and curation.get("review", {}).get("evidence") == REVIEW_REL
          and (ROOT / REVIEW_REL).is_file())
    check("curation publicEvidence is pending or matches the current page",
          curation.get("publicEvidence") is None
          or curation["publicEvidence"].get("contentSha256") == PAGE_SHA)
    check("curation scopeNote marks sorryAx status",
          "sorryAx-admittiert" in curation.get("scopeNote", ""))

    receipt = json.loads((ROOT / RECEIPT_REL).read_text(encoding="utf-8"))
    check("receipt unit and declaration", receipt.get("unit") == UNIT
          and receipt.get("declaration") == NAME)
    fca = receipt["wholeFileStatus"]["freshCompileAttempt"]
    check("receipt whole-file attempt exit 1 with 9 documented error lines",
          fca["exitCode"] == 1
          and fca["errorLineNumbers"] == [78, 80, 88, 116, 128, 131, 151, 168, 186]
          and fca["errorCount"] == 9)
    me = receipt["minimalExcerpt"]
    check("receipt excerpt exit 0", me["exitCode"] == 0)
    check("receipt recordEqualsPin TRUE (declaration-specific record comparison)",
          me["recordEqualsPin"] is True)
    check("receipt excerpt target record matches pin file",
          me["kernelExport"]["targetRecord"] == record)
    check("receipt excerpt probe exit 0, standard axioms, no sorryAx",
          me["axiomProbe"]["exitCode"] == 0
          and set(me["axiomProbe"]["axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
          and me["axiomProbe"]["noSorryAx"] is True)
    check("receipt declaration line byte-identical across versions",
          receipt["declarationLine"]["byteIdenticalAcrossVersions"] is True
          and receipt["declarationLine"]["lineNumbers"][SOURCE_REL] == 100)
    check("receipt head-move documented",
          receipt.get("repoHeadAtEvidenceTime", "").startswith("0fd9dfb")
          and receipt.get("queuePinCommit") == "b5b44c41028742449ac9ce5bdf80b3219718f2b6")
    check("receipt crossReference 2g sha matches file",
          receipt["wholeFileStatus"]["crossReference"]["referencedReceiptSha256"]
          == sha(ROOT / SISTER_2G_REL / "receipt.json"))
    full_log = (ROOT / EVIDENCE_DIR / "whole-file-compile-attempt-E067B2A3Derivative.log").read_text(encoding="utf-8")
    check("whole-file attempt log has 9 errors, none on slot defs",
          full_log.count(": error:") == 9
          and not any(f":{n}:" in full_log for n in (98, 99, 100, 101, 102)))
    sorry_lines = [l for l in full_log.splitlines() if "sorryAx" in l]
    check("whole-file log: sorryAx exactly at the three deriv theorems (error recovery)",
          len(sorry_lines) == 3
          and any("deriv_a3_prule" in l for l in sorry_lines)
          and any("deriv_a3closed_explicit" in l for l in sorry_lines)
          and any("deriv_forms_consistent" in l for l in sorry_lines), sorry_lines)
    check("whole-file log: a3_eq_closed and deriv_a3_eq_closed carry no sorryAx",
          any(l.startswith("'TotDeriv.a3_eq_closed'") and "sorryAx" not in l
              for l in full_log.splitlines())
          and any(l.startswith("'TotDeriv.deriv_a3_eq_closed'") and "sorryAx" not in l
              for l in full_log.splitlines()))
    probe_log = (ROOT / EVIDENCE_DIR / "axiom-probe-excerpt-a4.log").read_text(encoding="utf-8")
    check("probe log targets a4 first and has no sorryAx",
          NAME in probe_log.split("depends on axioms")[0] and "sorryAx" not in probe_log)
    check("probe log byte-identical with korrektur probe log",
          probe_log == (ROOT / "data/proof-atlas/evidence/a4_korrektur_7d005c89_b5b44c4/axiom-probe-a4.log").read_text(encoding="utf-8"))

    integrity = integrity_audit_evidence(ROOT, curation)
    check("schema-2 eight-principle integrity audit passes", integrity["ok"], integrity["errors"])
    reproduction_rel = EVIDENCE_DIR + "/reproduction/reproduction.json"
    reproduction = json.loads((ROOT / reproduction_rel).read_text(encoding="utf-8"))
    check("clean-room reproduction report passes with positive exit codes",
          reproduction.get("ok") is True
          and reproduction.get("recordEqualsPin") is True
          and reproduction.get("noSorryAx") is True
          and reproduction.get("exitCodes") == {"compile": 0, "kernelExport": 0, "axiomProbe": 0})
    check("curation reproduction report hash matches artifact",
          curation["reproductionEvidence"]["report"]["sha256"] == sha(ROOT / reproduction_rel))
    excerpt_source = ROOT / EVIDENCE_DIR / "minimal-excerpt-E067B2A3Derivative.lean"
    excerpt_parts = []
    for start, end in [(1, 1), (21, 28), (98, 100), (189, 189)]:
        excerpt_parts.extend(src_lines[start - 1:end])
    check("versioned excerpt regenerates byte-exactly from pinned source",
          excerpt_source.read_text(encoding="utf-8") == "\n".join(excerpt_parts) + "\n")
    check("reproduction script and inputs are versioned",
          (ROOT / "scripts/reproduce_a4_projekte_excerpt.py").is_file()
          and (ROOT / EVIDENCE_DIR / "reproduction-inputs.json").is_file())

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
    for anchor in ["theorem-detail", "proof-player", "visualization", "slot-calc",
                   "contour-svg", "prule-calc", "step-calc", "lean-proof", "copy-proof"]:
        check(f"page anchor id=\"{anchor}\"", f'id="{anchor}"' in page_text, anchor)
    check("page has 5 player steps", page_text.count('<article class="step') == 5)
    check("page documents queue item", UNIT in page_text)
    check("page documents BOTH items (geteilte Seite)",
          UNIT in page_text and SISTER_EIGEN in page_text)
    check("page documents eigen/ssz path", EIGEN_REL in page_text)
    check("page documents korrektur source path", SOURCE_REL in page_text)
    check("page documents name collision",
          SISTER_EIGEN in page_text and SISTER_KORREKTUR in page_text)
    check("page badge marks whole-file compile FAILURE honestly",
          "GESAMTDATEI KOMPILIERT NICHT" in page_text)
    check("page marks excerpt approach", "EXCERPT-ANSATZ" in page_text)
    check("page marks deriv theorems sorryAx-admitted for this version",
          "sorryAx-admittiert" in page_text)
    check("page states precise declaration-specific record comparison",
          "A4-Recordabgleich nachgewiesen" in page_text
          and "Keine allgemeine Versionunabhängigkeit" in page_text
          and "Record versionsunabhaengig bewiesen" not in page_text)
    check("page attributes value term to source, not kernel record",
          "Der Kernel-Record enthält <strong>kein Wertterm-Feld</strong>" in page_text
          and "Elaborierter Wertterm</strong> (Kernel-Record)" not in page_text)
    m = re.search(r'<pre id="lean-proof">(.*?)</pre>', page_text, re.DOTALL)
    check("lean-proof block present", m is not None)
    import html as _html
    check("source embed byte-exact", _html.unescape(m.group(1)) == source_path.read_text(encoding="utf-8"))
    for href in re.findall(r'href="(\.\./[^"]+)"', page_text):
        target = (ROOT / "proofs" / href).resolve()
        check("link target exists: " + href, target.is_file(), href)

    for params in [(2, 4, 1, 1, Fraction(1, 2)), (1, -2, 3, Fraction(-1, 2), Fraction(1, 4)),
                   (0, 5, 2, 1, 1), (Fraction(1, 4), Fraction(3, 2), Fraction(1, 2), -2, 2)]:
        ref = ref_vals(*params)
        check(f"reference identity bA3 == bCl {params}", ref["diff"] == 0 and ref["bA3"] == ref["bCl"])
        check(f"reference a4 == F*q/2 {params}", ref["a4"] == Fraction(params[0]) * Fraction(params[1]) / 2)

# ---------- Browser-Checks ----------
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"])
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "desktop")
        page.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(1500)
        check("five steps render", page.locator(".step").count() == 5, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page badge marks version status", "GESAMTDATEI KOMPILIERT NICHT" in body)
        check("page documents name collision transparently", "Namenskollision" in body)
        check("page states precise record comparison", "A4-RECORDABGLEICH NACHGEWIESEN" in body)
        check("page states sorryAx status honestly", "sorryAx-admittiert" in body)
        check("page states dyadic exactness", "dyadisch" in body)

        def slot():
            return page.locator("#slot-calc").inner_text()

        def prule():
            return page.locator("#prule-calc").inner_text()

        def stepcalc():
            return page.locator("#step-calc").inner_text()

        def last_num(line):
            ms = NUMBER.findall(line)
            return float(ms[-1]) if ms else None

        def line_starting(text, prefix):
            for line in text.split("\n"):
                if line.startswith(prefix):
                    return line
            return ""

        def check_lab(F, q, r, DF, Dq, label):
            for sel, val in [("#F", F), ("#q", q), ("#r", r), ("#DF", DF), ("#Dq", Dq)]:
                set_range(page, sel, val)
            page.wait_for_timeout(150)
            ref = ref_vals(F, q, r, DF, Dq)
            text = slot()
            check(f"{label}: a4 value", close(last_num(line_starting(text, "a4(F,q)")), ref["a4"]), text[:200])
            check(f"{label}: beitragA3 value", close(last_num(line_starting(text, "Beitrag in a3:")), ref["bA3"]))
            check(f"{label}: beitragClosed value", close(last_num(line_starting(text, "Entsprechung in a3closed:")), ref["bCl"]))
            diff = num_after(text, "Differenz = ")
            check(f"{label}: diff exactly 0 (dyadic)", diff == 0.0 and "exakt 0" in text, f"diff={diff}")
            check(f"{label}: reference diff exactly 0 (Fraction)", ref["diff"] == 0)
            ptext = prule()
            check(f"{label}: Da4 value", close(last_num(line_starting(ptext, "D(a4)")), ref["Da4"]), ptext[:200])
            check(f"{label}: contour svg rendered",
                  page.locator("#contour-svg rect").count() > 900
                  and page.locator("#contour-svg path").count() == 2
                  and page.locator("#contour-svg circle").count() == 1,
                  page.locator("#contour-svg rect").count())
            sc = stepcalc()
            check(f"{label}: step-calc present", len(sc) > 40, sc[:80])

        check_lab(2, 4, 1, 1, 0.5, "defaults F=2,q=4,r=1,DF=1,Dq=0.5")
        check_lab(1, -2, 3, -0.5, 0.25, "vorzeichenmix F=1,q=-2")
        check_lab(0, 5, 2, 1, 1, "F=0 degeneriert")
        check_lab(0.25, 1.5, 0.5, -2, 2, "dyadische Feinwerte")

        page.click("#reset")
        page.wait_for_timeout(150)
        check("player reset shows step 1",
              page.locator(".step.active h3").inner_text().startswith("1."))
        check("step-calc shows Schritt 1", "Schritt 1" in stepcalc(), stepcalc()[:80])
        markers = ["Schritt 1", "Schritt 2", "Schritt 3", "Schritt 4", "Schritt 5"]
        for i in range(1, 5):
            page.click("#next")
            page.wait_for_timeout(150)
            active = page.locator(".step.active h3").inner_text()
            check(f"player next -> step {i + 1}", active.startswith(f"{i + 1}."), active)
            check(f"step-calc syncs to Schritt {i + 1}", markers[i] in stepcalc(), stepcalc()[:80])
        check("step-count shows 5/5", "5/5" in page.locator("#step-count").inner_text(),
              page.locator("#step-count").inner_text())
        sc = stepcalc()
        check("step 5 shows kernel facts", "Schritt 5" in sc and "kind=def" in sc, sc[:200])
        page.click("#prev")
        page.wait_for_timeout(150)
        check("player prev -> step 4",
              page.locator(".step.active h3").inner_text().startswith("4."))

        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1200)
        check("mobile: five steps render", mobile.locator(".step").count() == 5)
        check("mobile: contour sichtbar", mobile.locator("#contour-svg").is_visible())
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
