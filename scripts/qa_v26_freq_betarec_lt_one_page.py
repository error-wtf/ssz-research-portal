#!/usr/bin/env python3
"""QA for betarec_lt_one-02888e5f9e and its upper-bound proof page.

Usage: python3 scripts/qa_v26_freq_betarec_lt_one_page.py BASE_URL OUT_DIR [pre|post]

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
UNIT = "betarec_lt_one-02888e5f9e"
PAGE_REL = "proofs/ssz-v26-freq-betarec-lt-one.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/v26-freq-betarec-lt-one.md"
GOLD_REL = "data/proof-atlas/review/v26-freq-betarec-lt-one-principles.csv"
EV = "data/proof-atlas/evidence/v26_freq_betarec_lt_one_b64ceaa0_0bf3722"
PIN_REL = "data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_lt_one.jsonl"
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

    def distance(u: Fraction) -> Fraction:
        return 1 - beta(u)

    expected = {
        Fraction(4): (Fraction(3, 5), Fraction(2, 5)),
        Fraction(2): (Fraction(1, 3), Fraction(2, 3)),
        Fraction(1): (Fraction(0), Fraction(1)),
        Fraction(1, 4): (Fraction(-3, 5), Fraction(8, 5)),
        Fraction(16): (Fraction(15, 17), Fraction(2, 17)),
        Fraction(256): (Fraction(255, 257), Fraction(2, 257)),
    }
    for u, (want_beta, want_distance) in expected.items():
        got = beta(u)
        check(f"math exact beta u={u}", got == want_beta, got)
        check(f"math exact upper distance u={u}", distance(u) == want_distance == 2 / (u + 1), distance(u))
        check(f"math strict upper bound u={u}", got < 1 and distance(u) > 0, got)
    for u in (Fraction(1, 16), Fraction(1, 2), Fraction(37, 10), Fraction(16), Fraction(1000000)):
        got = beta(u)
        check(f"math strict upper additional u={u}", got < 1, got)
        check(f"math positive distance additional u={u}", distance(u) == 2 / (u + 1) > 0, distance(u))
    check("math upper limit approached not reached", beta(Fraction(1000000)) < 1
          and distance(Fraction(1000000)) == Fraction(2, 1000001)
          and abs(float(beta(Fraction(1000000))) - 1) < 0.00001, beta(Fraction(1000000)))
    def values_frequencies(f0: Fraction) -> tuple[Fraction, Fraction]:
        fp, fm = 2 * f0, f0 / 2
        return (fp - fm) / (fp + fm), 2 * fm / (fp + fm)
    check("math beta independent of f0", values_frequencies(Fraction(3))[0]
          == values_frequencies(Fraction(17))[0] == Fraction(3, 5))
    check("math distance independent of f0", values_frequencies(Fraction(3))[1]
          == values_frequencies(Fraction(17))[1] == Fraction(2, 5))
    check("math counterexample fPlus=2 fMinus=-1 gives beta=3", Fraction(2 - (-1), 2 + (-1)) == 3
          and not Fraction(3) < 1)
    check("math counterexample fPlus=-2 fMinus=1 gives beta=3", Fraction(-2 - 1, -2 + 1) == 3
          and not Fraction(3) < 1)
    lean_zero_denominator_beta = Fraction(0)  # Lean: (1-(-1))/(1+(-1)) = 2/0 = 0
    check("math totalized division degeneration beta=0", lean_zero_denominator_beta == 0
          and lean_zero_denominator_beta < 1 and Fraction(1) + Fraction(-1) == 0)

    # ---------- local artifact pins ----------
    pin_records = [json.loads(line) for line in (ROOT / PIN_REL).read_text().splitlines()
                   if line.startswith("{")]
    check("pin single record", len(pin_records) == 1)
    rec = pin_records[0]
    check("pin name", rec["name"] == "SSZ.V26.Freq.betaRec_lt_one")
    check("pin axioms whitelist", rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"])
    check("pin elaborated type", "betaRec" in rec["elaboratedType"] and "Real.instLT.lt" in rec["elaboratedType"],
          rec["elaboratedType"])
    check("pin typeDeps/proofDeps counts", len(rec["typeDeps"]) == 8 and len(rec["proofDeps"]) == 157,
          (len(rec["typeDeps"]), len(rec["proofDeps"])))
    pd = set(rec["proofDeps"])
    check("pin component proofDeps", {
        "SSZ.V26.Freq.betaRec", "div_lt_one", "SSZ.V26.Freq.fSum_pos",
        "SSZ.V26.Freq.RecipDoppler.hfMinus"} <= pd)
    check("pin honest non-direct hypotheses", not {
        "SSZ.V26.Freq.RecipDoppler.hfPlus", "SSZ.V26.Freq.RecipDoppler.hf0",
        "SSZ.V26.Freq.RecipDoppler.hprod", "SSZ.V26.Freq.neg_one_lt_betaRec",
        "SSZ.V26.Freq.betaRec_mem_Ioo"} & pd)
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
    check("probe target first", "betaRec_lt_one" in axiom_lines[0])
    check("probe no sorryAx", "sorryAx" not in probe)
    check("compile log ENDE 0", (ROOT / EV / "run1/compile.log").read_text().rstrip().endswith("ENDE 0"))
    history = json.loads((ROOT / EV / "history-verification.json").read_text())
    check("history three revisions byte-identical", history["allByteIdentical"] is True
          and len(history["results"]) == 3
          and all(item["byteIdenticalToE033990"] for item in history["results"]))
    check("history block hash", all(item["blockSha256"] ==
          "83c843e6481ccdc1765a82296924ad0279cbc4e15debb56e3beb4bcfeff62ca1"
          for item in history["results"]))
    source = (ROOT.parent / "beweise-repo" / SOURCE_REL).read_text()
    check("source hash and target lines", sha(ROOT.parent / "beweise-repo" / SOURCE_REL) == SOURCE_SHA
          and source.splitlines()[63:66] == [
              "theorem betaRec_lt_one : betaRec R < 1 := by",
              "  unfold betaRec",
              "  exact (div_lt_one (fSum_pos R)).mpr (by linarith [R.hfMinus])"])
    page_text = (ROOT / PAGE_REL).read_text()
    blocks = re.findall(r"<details><summary>Gesamte Quelle anzeigen</summary><pre>(.*?)</pre></details>",
                        page_text, re.S)
    check("embedded full source byte-exact", len(blocks) == 1 and html.unescape(blocks[0]) == source)

    # ---------- curation record and queue state ----------
    curation = json.loads((ROOT / CURATION_REL).read_text())
    check("curation id/fullName", curation["id"] == UNIT
          and curation["fullName"] == "SSZ.V26.Freq.betaRec_lt_one")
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
                "scripts/reproduce_v26_freq_betarec_lt_one_unit.py",
                "scripts/build_v26_freq_betarec_lt_one_page.py",
                "scripts/qa_v26_freq_betarec_lt_one_page.py",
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
        check("title theorem id", "betaRec_lt_one" in page.title())
        check("header theorem detail", page.locator("#theorem-detail h1 code").inner_text()
              == "SSZ.V26.Freq.betaRec_lt_one")
        check("source sha visible", SOURCE_SHA in page.inner_text("#theorem-detail"))
        check("elaborated type present", "Real.instLT.lt" in page.inner_text("main"))
        check("three honest player steps", page.locator(".proof-player article.step").count() == 3)
        check("full source details present", page.locator("text=Gesamte Quelle anzeigen").count() == 1)
        check("typeDeps/proofDeps details present", page.locator("text=typeDeps").count() >= 1
              and page.locator("text=proofDeps").count() >= 1)
        check("sister page crosslinks present",
              page.locator("a[href='ssz-v26-freq-betarec-mem-ioo.html']").count() >= 1
              and page.locator("a[href='ssz-v26-freq-betarec-sq-add-drec-sq.html']").count() >= 1)
        check("counterexamples and degeneration present", "Gegenbeispiele" in page.inner_text("main")
              and "Hypothesenunabhängigkeit" in page.inner_text("main"))
        check("open upper endpoint marker present", page.locator("#upper-bound").count() == 1
              and page.get_attribute("#upper-bound", "cx") == "510")

        def calc():
            return page.inner_text("#calc")

        page.click('[data-preset="2"]')  # u=4
        text = calc()
        check("viz u=4 beta from frequencies", "β(Frequenzen)=(f₊−f₋)/(f₊+f₋)=0.600000000" in text, text)
        check("viz u=4 beta from u", "β(u)=(u−1)/(u+1)=0.600000000" in text)
        check("viz u=4 exact beta and distance", "exakt: β=3/5, 1−β=2/5" in text, text)
        check("viz u=4 distance from frequencies",
              "1−β(Frequenzen)=2f₋/(f₊+f₋)=0.400000000 > 0: true" in text, text)
        check("viz u=4 distance from u", "1−β(u)=2/(u+1)=0.400000000 > 0: true" in text)
        check("viz u=4 strict upper and endpoint not reached",
              "obere Schranke β<1: true" in text and "Endpunkt +1 erreicht: false" in text)
        cx = float(page.get_attribute("#beta-point", "cx"))
        check("viz u=4 point and distance bar", abs(cx - 422) < 1e-6
              and float(page.get_attribute("#upper-distance-line", "x1")) == cx
              and page.get_attribute("#upper-distance-line", "x2") == "510", cx)

        page.click('[data-preset="1"]')
        check("viz u=2 exact", "exakt: β=1/3, 1−β=2/3" in calc(), calc())
        page.click('[data-preset="0"]')
        check("viz u=1 exact", "exakt: β=0, 1−β=1" in calc(), calc())
        page.click('[data-preset="4"]')
        check("viz u=16 exact", "exakt: β=15/17, 1−β=2/17" in calc(), calc())
        page.click('[data-preset="8"]')
        check("viz u=256 exact", "exakt: β=255/257, 1−β=2/257" in calc(), calc())
        page.click('[data-preset="-2"]')
        check("viz u=1/4 exact", "exakt: β=-3/5, 1−β=8/5" in calc(), calc())

        page.click('[data-preset="2"]')
        page.locator("#f0").fill("6")
        page.locator("#f0").dispatch_event("input")
        text = calc()
        check("viz f0 slider changes frequencies", "f₀=6.00 Hz" in text
              and "f₊=12.000000000" in text and "f₋=3.000000000" in text, text)
        check("viz beta and distance independent of f0",
              "β(Frequenzen)=(f₊−f₋)/(f₊+f₋)=0.600000000" in text
              and "1−β(Frequenzen)=2f₋/(f₊+f₋)=0.400000000 > 0: true" in text
              and "1−β(u)=2/(u+1)=0.400000000 > 0: true" in text)
        page.locator("#logu").fill("0")
        page.locator("#logu").dispatch_event("input")
        check("viz logu slider updates to beta zero", "exakt: β=0, 1−β=1" in calc())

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
        mobile.on("console", lambda m: report["consoleErrors"].append(m.text)
                  if m.type == "error" else None)
        mobile.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        mobile.on("response", lambda r: report["responseErrors"].append(f"{r.status} {r.url}")
                  if r.status >= 400 else None)
        mobile.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        mobile.click('[data-preset="2"]')
        check("mobile viz works", "exakt: β=3/5, 1−β=2/5" in mobile.inner_text("#calc"))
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
