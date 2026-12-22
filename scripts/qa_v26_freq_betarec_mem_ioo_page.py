#!/usr/bin/env python3
"""QA for betarec_mem_ioo-04263ec48b and its open-interval proof page.

Usage: python3 scripts/qa_v26_freq_betarec_mem_ioo_page.py BASE_URL OUT_DIR [pre|post]

pre expects publicEvidence=null and queue 13/14 with only publicly_reachable false;
post expects registered publicEvidence and a complete 14/14 queue item. Mathematical
expectations are computed independently with exact rational arithmetic.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import html
import json
import math
import os
from pathlib import Path
import re
import sys
import urllib.request

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
UNIT = "betarec_mem_ioo-04263ec48b"
PAGE_REL = "proofs/ssz-v26-freq-betarec-mem-ioo.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/v26-freq-betarec-mem-ioo.md"
GOLD_REL = "data/proof-atlas/review/v26-freq-betarec-mem-ioo-principles.csv"
EV = "data/proof-atlas/evidence/v26_freq_betarec_mem_ioo_b64ceaa0_0bf3722"
PIN_REL = "data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_mem_ioo.jsonl"
SOURCE_SHA = "b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82"
SOURCE_REL = "forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fetch(base: str, rel: str) -> tuple[int, bytes]:
    try:
        with urllib.request.urlopen(f"{base}/{rel}", timeout=30) as response:
            return response.status, response.read()
    except urllib.error.HTTPError as error:
        return error.code, error.read()


def main() -> int:
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    public = base.startswith("https://")
    expect = sys.argv[3] if len(sys.argv) > 3 else ("post" if public else "pre")
    assert expect in ("pre", "post")
    page_sha = sha(ROOT / PAGE_REL)
    report = {"unit": UNIT, "base": base, "public": public, "expect": expect,
              "pageSha256": page_sha, "checks": [], "consoleErrors": [],
              "pageErrors": [], "responseErrors": [], "screenshots": [], "ok": False}

    def check(name, condition, detail=""):
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)[:400]})
        if not condition:
            report["failure"] = name
        print(("PASS " if condition else "FAIL ") + name + ("" if condition else f" → {detail}"))

    # ---------- independent exact mathematics ----------
    def beta(u: Fraction) -> Fraction:
        return (u - 1) / (u + 1)

    expected = {
        Fraction(4): (Fraction(3, 5), Fraction(8, 5), Fraction(2, 5)),
        Fraction(2): (Fraction(1, 3), Fraction(4, 3), Fraction(2, 3)),
        Fraction(1): (Fraction(0), Fraction(1), Fraction(1)),
        Fraction(1, 2): (Fraction(-1, 3), Fraction(2, 3), Fraction(4, 3)),
        Fraction(1, 4): (Fraction(-3, 5), Fraction(2, 5), Fraction(8, 5)),
    }
    for u, (want, lower, upper) in expected.items():
        got = beta(u)
        check(f"math exact beta u={u}", got == want, got)
        check(f"math exact distances u={u}", got + 1 == lower and 1 - got == upper,
              (got + 1, 1 - got))
        check(f"math strict open interval u={u}", -1 < got < 1, got)
        check(f"math reciprocity sign u={u}", beta(1 / u) == -got, beta(1 / u))
    for u in (Fraction(1, 16), Fraction(1, 2), Fraction(37, 10), Fraction(16), Fraction(1000000)):
        got = beta(u)
        check(f"math strict bounds additional u={u}", -1 < got < 1, got)
        check(f"math lower distance positive u={u}", got + 1 > 0, got + 1)
        check(f"math upper distance positive u={u}", 1 - got > 0, 1 - got)
    check("math upper limit approached not reached", beta(Fraction(1000000)) < 1
          and abs(float(beta(Fraction(1000000))) - 1) < 0.00001, beta(Fraction(1000000)))
    check("math lower limit approached not reached", beta(Fraction(1, 1000000)) > -1
          and abs(float(beta(Fraction(1, 1000000))) + 1) < 0.00001, beta(Fraction(1, 1000000)))
    # f0 cancels exactly for u=4: fPlus=2*f0, fMinus=f0/2.
    def beta_frequencies(f0: Fraction) -> Fraction:
        fp, fm = 2 * f0, f0 / 2
        return (fp - fm) / (fp + fm)
    check("math beta independent of f0", beta_frequencies(Fraction(3)) == beta_frequencies(Fraction(17)) == Fraction(3, 5))
    # Genuine counterexamples outside RecipDoppler and Lean's totalized-division degeneration.
    check("math counterexample fPlus=2 fMinus=-1 gives beta=3", Fraction(2 - (-1), 2 + (-1)) == 3
          and not Fraction(3) < 1)
    check("math counterexample fPlus=-1 fMinus=2 gives beta=-3", Fraction(-1 - 2, -1 + 2) == -3
          and not -1 < Fraction(-3))
    lean_zero_denominator_beta = Fraction(0)  # Lean: (1-(-1))/(1+(-1)) = 2/0 = 0
    check("math totalized division degeneration beta=0", lean_zero_denominator_beta == 0
          and -1 < lean_zero_denominator_beta < 1)

    # ---------- local artifact pins ----------
    pin_records = [json.loads(line) for line in (ROOT / PIN_REL).read_text().splitlines()
                   if line.startswith("{")]
    check("pin single record", len(pin_records) == 1)
    rec = pin_records[0]
    check("pin name", rec["name"] == "SSZ.V26.Freq.betaRec_mem_Ioo")
    check("pin axioms whitelist", rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"])
    check("pin elaborated type", "betaRec" in rec["elaboratedType"] and "Set.Ioo" in rec["elaboratedType"],
          rec["elaboratedType"])
    check("pin typeDeps/proofDeps counts", len(rec["typeDeps"]) == 13 and len(rec["proofDeps"]) == 14,
          (len(rec["typeDeps"]), len(rec["proofDeps"])))
    pd = set(rec["proofDeps"])
    check("pin component proofDeps", {
        "SSZ.V26.Freq.betaRec", "SSZ.V26.Freq.neg_one_lt_betaRec",
        "SSZ.V26.Freq.betaRec_lt_one", "And.intro"} <= pd)
    check("pin honest non-direct hypotheses", not {
        "SSZ.V26.Freq.RecipDoppler.hfPlus", "SSZ.V26.Freq.RecipDoppler.hfMinus",
        "SSZ.V26.Freq.RecipDoppler.hf0", "SSZ.V26.Freq.RecipDoppler.hprod",
        "SSZ.V26.Freq.fSum_pos"} & pd)
    r1 = json.loads((ROOT / EV / "run1/reproduction.json").read_text())
    r2 = json.loads((ROOT / EV / "run2/reproduction.json").read_text())
    check("reproduction ok/recordEqualsPin/noSorryAx",
          all(r["ok"] is True and r["recordEqualsPin"] is True and r["noSorryAx"] is True
              for r in (r1, r2)))
    check("reproduction exitCodes both runs",
          all(r["exitCodes"] == {"compile": 0, "kernelExport": 0, "axiomProbe": 0}
              for r in (r1, r2)))
    check("reproduction record equals pin", r1["targetRecord"] == rec and r2["targetRecord"] == rec)
    for rel in ("AxiomProbe.lean", "compile.log", "kernel-export.raw.log", "axiom-probe.log",
                "target.jsonl", "reproduction.json"):
        check(f"run1/run2 byte-identical {rel}",
              (ROOT / EV / "run1" / rel).read_bytes() == (ROOT / EV / "run2" / rel).read_bytes())
    check("olean hashes identical across runs",
          r1["artifactSha256"]["targetOlean"] == r2["artifactSha256"]["targetOlean"]
          and r1["artifactSha256"]["dependencyOlean"] == r2["artifactSha256"]["dependencyOlean"])
    probe = (ROOT / EV / "run1/axiom-probe.log").read_text()
    axiom_lines = [line for line in probe.splitlines() if "depends on axioms" in line]
    check("probe covers 41 theorems", len(axiom_lines) == 41, len(axiom_lines))
    check("probe target first", "betaRec_mem_Ioo" in axiom_lines[0])
    check("probe no sorryAx", "sorryAx" not in probe)
    check("compile log ENDE 0", (ROOT / EV / "run1/compile.log").read_text().rstrip().endswith("ENDE 0"))
    history = json.loads((ROOT / EV / "history-verification.json").read_text())
    check("history three revisions byte-identical", history["allByteIdentical"] is True
          and len(history["results"]) == 3
          and all(item["byteIdenticalToE033990"] for item in history["results"]))
    check("history block hash", all(item["blockSha256"] ==
          "e9d579b118f58717cfd2c882f6d3ccbbe9003e140518424aa593862050a35d5e"
          for item in history["results"]))
    source = (ROOT.parent / "beweise-repo" / SOURCE_REL).read_text()
    check("source hash and target lines", sha(ROOT.parent / "beweise-repo" / SOURCE_REL) == SOURCE_SHA
          and source.splitlines()[72:74] == [
              "theorem betaRec_mem_Ioo : betaRec R ∈ Set.Ioo (-1 : ℝ) 1 :=",
              "  ⟨neg_one_lt_betaRec R, betaRec_lt_one R⟩"])
    page_text = (ROOT / PAGE_REL).read_text()
    blocks = re.findall(r"<details><summary>Gesamte Quelle anzeigen</summary><pre>(.*?)</pre></details>",
                        page_text, re.S)
    check("embedded full source byte-exact", len(blocks) == 1 and html.unescape(blocks[0]) == source)

    # ---------- curation record and queue state ----------
    curation = json.loads((ROOT / CURATION_REL).read_text())
    check("curation id/fullName", curation["id"] == UNIT
          and curation["fullName"] == "SSZ.V26.Freq.betaRec_mem_Ioo")
    check("curation source hashes", curation["fullSourceSha256"] == SOURCE_SHA
          and curation["sourceHash"] == SOURCE_SHA[:16])
    check("curation review schema 2", curation["review"]["schemaVersion"] == 2
          and curation["review"]["status"] == "verified")
    check("curation derivationVerifiedScope non-empty",
          isinstance(curation.get("derivationVerifiedScope"), str)
          and bool(curation["derivationVerifiedScope"].strip()))
    audit = curation.get("integrityAudit", {})
    check("curation integrityAudit complete",
          audit.get("schemaVersion") == 1 and audit.get("status") == "verified"
          and audit.get("openFindings") == [] and audit.get("policy") == "docs/SCIENTIFIC_INTEGRITY.md"
          and audit.get("report") == REVIEW_REL and audit.get("goldSet") == GOLD_REL
          and bool(audit.get("auditor", "").strip()) and bool(audit.get("checkedAt", "").strip()))
    check("curation detailPage/player/visualization anchors",
          curation["detailPage"]["path"] == PAGE_REL and curation["detailPage"]["anchor"] == "theorem-detail"
          and curation["proofPlayer"]["anchor"] == "proof-player"
          and curation["visualization"]["anchor"] == "visualization")
    queue = json.loads((ROOT / "data/proof-atlas/queue-items.json").read_text())
    items = queue["items"] if isinstance(queue, dict) and "items" in queue else queue
    item = next(it for it in items if it.get("id") == UNIT)
    flags = item["fields"]
    if expect == "post":
        check("public queue item complete 14/14", item["complete"] is True
              and all(flags.values()) and item["nextActions"] == [], flags)
        pe = curation.get("publicEvidence")
        check("public publicEvidence registered", isinstance(pe, dict)
              and pe.get("httpStatus") == 200 and pe.get("contentSha256") == page_sha
              and pe.get("sourceHash") == SOURCE_SHA[:16], pe)
    else:
        check("pre-deploy publicEvidence null", curation.get("publicEvidence") is None)
        expected_flags = {k: (k != "publicly_reachable") for k in flags}
        check("pre-deploy queue 13/14 only publicly_reachable open",
              flags == expected_flags and item["complete"] is False, flags)

    # ---------- HTTP artifact availability ----------
    for rel in (PAGE_REL, PIN_REL, CURATION_REL, REVIEW_REL, GOLD_REL,
                f"{EV}/receipt.json", f"{EV}/history-verification.json",
                f"{EV}/run1/compile.log", f"{EV}/run1/axiom-probe.log",
                f"{EV}/run1/kernel-export.raw.log", f"{EV}/run1/reproduction.json",
                f"{EV}/run1/target.jsonl", f"{EV}/run2/reproduction.json",
                f"{EV}/reproduction-inputs.json",
                "scripts/reproduce_v26_freq_betarec_mem_ioo_unit.py",
                "scripts/build_v26_freq_betarec_mem_ioo_page.py",
                "scripts/qa_v26_freq_betarec_mem_ioo_page.py",
                "data/proof-atlas/curation-index.json", "data/proof-atlas/work-queue.json"):
        status, body = fetch(base, rel)
        check(f"http 200 {rel}", status == 200, status)
        if rel == PAGE_REL and status == 200:
            check("served page byte-identical to local", hashlib.sha256(body).hexdigest() == page_sha)
        if rel == CURATION_REL and status == 200 and expect == "post":
            served = json.loads(body)
            check("served curation record byte-identical",
                  hashlib.sha256(body).hexdigest() == sha(ROOT / CURATION_REL))
            check("served publicEvidence consistent",
                  (served.get("publicEvidence") or {}).get("contentSha256") == page_sha)

    # ---------- browser interaction ----------
    with sync_playwright() as p:
        browser = p.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"])
        page = browser.new_page(viewport={"width": 1280, "height": 900})
        page.on("console", lambda m: report["consoleErrors"].append(m.text)
                if m.type == "error" else None)
        page.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        page.on("response", lambda r: report["responseErrors"].append(f"{r.status} {r.url}")
                if r.status >= 400 else None)
        page.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        check("title theorem id", "betaRec_mem_Ioo" in page.title())
        check("header theorem detail", page.locator("#theorem-detail h1 code").inner_text()
              == "SSZ.V26.Freq.betaRec_mem_Ioo")
        check("source sha visible", SOURCE_SHA in page.inner_text("#theorem-detail"))
        check("elaborated type present", "Set.Ioo" in page.inner_text("main"))
        check("three honest player steps", page.locator(".proof-player article.step").count() == 3)
        check("full source details present", page.locator("text=Gesamte Quelle anzeigen").count() == 1)
        check("typeDeps/proofDeps details present", page.locator("text=typeDeps").count() >= 1
              and page.locator("text=proofDeps").count() >= 1)
        check("sister page crosslinks present",
              page.locator("a[href='ssz-v26-freq-betarec-sq-add-drec-sq.html']").count() >= 1
              and page.locator("a[href='ssz-v26-freq-drec-eq-inv-gammarec.html']").count() >= 1)
        check("counterexamples and degeneration present", "Gegenbeispiele" in page.inner_text("main")
              and "Hypothesenunabhängigkeit" in page.inner_text("main"))
        check("open endpoint markers present", page.locator("#lower-bound").count() == 1
              and page.locator("#upper-bound").count() == 1
              and page.get_attribute("#lower-bound", "cx") == "70"
              and page.get_attribute("#upper-bound", "cx") == "510")

        def calc():
            return page.inner_text("#calc")

        page.click('[data-preset="2"]')  # u=4
        text = calc()
        check("viz u=4 beta from frequencies", "β(Frequenzen)=(f₊−f₋)/(f₊+f₋)=0.600000000" in text, text)
        check("viz u=4 beta from u", "β(u)=(u−1)/(u+1)=0.600000000" in text)
        check("viz u=4 exact beta and distances", "exakt: β=3/5, β+1=8/5, 1−β=2/5" in text, text)
        check("viz u=4 open membership true", "offene Mitgliedschaft −1<β<1: true" in text)
        check("viz u=4 zero formula delta", "Differenz=0.000e+0" in text)
        cx = float(page.get_attribute("#beta-point", "cx"))
        check("viz u=4 point inside open interval", 70 < cx < 510 and abs(cx - 422) < 1e-6, cx)

        page.click('[data-preset="1"]')  # u=2
        check("viz u=2 exact beta", "exakt: β=1/3, β+1=4/3, 1−β=2/3" in calc(), calc())
        page.click('[data-preset="0"]')  # u=1
        check("viz u=1 beta zero", "exakt: β=0, β+1=1, 1−β=1" in calc(), calc())
        page.click('[data-preset="-1"]')  # u=1/2
        check("viz u=1/2 exact negative beta", "exakt: β=-1/3, β+1=2/3, 1−β=4/3" in calc(), calc())
        page.click('[data-preset="-2"]')  # u=1/4
        check("viz u=1/4 exact negative beta", "exakt: β=-3/5, β+1=2/5, 1−β=8/5" in calc(), calc())

        page.click('[data-preset="2"]')
        page.locator("#f0").fill("6")
        page.locator("#f0").dispatch_event("input")
        text = calc()
        check("viz f0 slider changes frequencies", "f₀=6.00 Hz" in text
              and "f₊=12.000000000" in text and "f₋=3.000000000" in text, text)
        check("viz beta independent of f0", "β(Frequenzen)=(f₊−f₋)/(f₊+f₋)=0.600000000" in text
              and "β(u)=(u−1)/(u+1)=0.600000000" in text and "Differenz=0.000e+0" in text)
        page.locator("#logu").fill("0")
        page.locator("#logu").dispatch_event("input")
        check("viz logu slider updates to beta zero", "exakt: β=0, β+1=1, 1−β=1" in calc())

        # proof player (3 steps)
        check("player initial count", page.inner_text("#step-count") == "Schritt 1/3")
        check("player step1 formula sync", page.inner_text("#step-formula").startswith("Schritt 1"))
        page.click("#next")
        check("player next", page.inner_text("#step-count") == "Schritt 2/3")
        check("player step2 formula sync", page.inner_text("#step-formula").startswith("Schritt 2"))
        check("player step2 visible", page.locator(".step.active h3").inner_text().startswith("2."))
        page.click("#next")
        check("player step3", page.inner_text("#step-count") == "Schritt 3/3")
        check("player step3 formula sync", page.inner_text("#step-formula").startswith("Schritt 3"))
        page.click("#next")
        check("player next clamped at 3", page.inner_text("#step-count") == "Schritt 3/3")
        page.click("#prev")
        check("player prev", page.inner_text("#step-count") == "Schritt 2/3")
        page.locator("#step-slider").fill("0")
        page.locator("#step-slider").dispatch_event("input")
        check("player slider reset", page.inner_text("#step-count") == "Schritt 1/3")
        page.click("#play")
        check("player play toggles pause label", "Pause" in page.inner_text("#play"))
        page.click("#play")
        check("player pause toggles back", "Automatisch" in page.inner_text("#play"))
        page.click("#reset")
        check("player reset button", page.inner_text("#step-count") == "Schritt 1/3")

        page.screenshot(path=str(out / "desktop.png"), full_page=True)
        report["screenshots"].append("desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        mobile.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        mobile.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        mobile.click('[data-preset="2"]')
        check("mobile viz works", "exakt: β=3/5, β+1=8/5, 1−β=2/5" in mobile.inner_text("#calc"))
        overflow = mobile.evaluate(
            "document.documentElement.scrollWidth - document.documentElement.clientWidth")
        check("mobile no horizontal overflow", overflow <= 1, overflow)
        mobile.click("#next")
        check("mobile player works", mobile.inner_text("#step-count") == "Schritt 2/3")
        mobile.screenshot(path=str(out / "mobile.png"), full_page=True)
        report["screenshots"].append("mobile.png")
        browser.close()

    check("no console errors", not report["consoleErrors"], report["consoleErrors"][:3])
    check("no page errors", not report["pageErrors"], report["pageErrors"][:3])
    check("no response errors", not report["responseErrors"], report["responseErrors"][:3])

    report["ok"] = all(c["ok"] for c in report["checks"])
    report["passed"] = sum(1 for c in report["checks"] if c["ok"])
    report["total"] = len(report["checks"])
    (out / "report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print(f"QA {'OK' if report['ok'] else 'FAILED'} {report['passed']}/{report['total']}")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
