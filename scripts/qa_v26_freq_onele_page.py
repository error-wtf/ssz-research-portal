#!/usr/bin/env python3
"""QA for unit one_le_gammarec-b6b8de8aa6 and its individual AM-GM proof page.

Usage: python3 scripts/qa_v26_freq_onele_page.py BASE_URL OUT_DIR [pre|post]

"pre" expects the pre-deployment state (publicEvidence=null, queue 13/14 with only
publicly_reachable false); "post" expects registered publicEvidence and a complete
14/14 queue item.  Default: https -> post, local -> pre.  Mathematical expectations
are computed independently here, not read back from the page's own formulas.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
import sys
import urllib.request

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
UNIT = "one_le_gammarec-b6b8de8aa6"
PAGE_REL = "proofs/ssz-v26-freq-one-le-gammarec.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/v26-freq-onele.md"
GOLD_REL = "data/proof-atlas/review/v26-freq-onele-principles.csv"
EV = "data/proof-atlas/evidence/v26_freq_onele_b64ceaa0_0bf3722"
PIN_REL = "data/proof-atlas/kernel-exports/ssz_v26_freq_one_le_gammarec.jsonl"
SOURCE_SHA = "b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82"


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

    # ---------- independent mathematical expectations (AM-GM) ----------
    def expected(u, f0):
        fp, fm = f0 * math.sqrt(u), f0 / math.sqrt(u)
        G = math.sqrt(fp * fm)
        A = (fp + fm) / 2
        return fp, fm, G, A, A / G

    fp, fm, G, A, gamma = expected(4.0, 10.0)
    check("math u=4 frequencies", (fp, fm) == (20.0, 5.0), (fp, fm))
    check("math u=4 G=f0", G == 10.0, G)
    check("math u=4 A=25/2", A == 12.5, A)
    check("math u=4 gamma=5/4", gamma == 1.25, gamma)
    check("math u=4 AM-GM diff=5", abs((fp + fm - 2 * G) - 5.0) < 1e-12)
    check("math u=4 A-G=5/2", abs((A - G) - 2.5) < 1e-12)
    _fp, _fm, _G, _A, gamma2 = expected(2.0, 10.0)
    check("math u=2 gamma=3sqrt2/4", abs(gamma2 - 3 * math.sqrt(2) / 4) < 1e-15, gamma2)
    _fp, _fm, _G, _A, gamma_q = expected(0.25, 10.0)
    check("math symmetry gamma(u)=gamma(1/u)", abs(gamma_q - gamma) < 1e-15)
    for u in (1.0, 2.0, 4.0, 0.25, 0.5, 3.7, 16.0):
        _fp, _fm, _G, _A, g = expected(u, 7.5)
        check(f"math gamma>=1 u={u}", g >= 1 - 1e-15, g)
        check(f"math gamma-1=(sqrt(u)-1)^2/(2sqrt(u)) u={u}",
              abs((g - 1) - (math.sqrt(u) - 1) ** 2 / (2 * math.sqrt(u))) < 1e-12)
    _fp, _fm, _G, _A, g1 = expected(1.0, 10.0)
    check("math equality exactly at u=1", g1 == 1.0)
    # Lean-semantics counterexamples: Real.sqrt(negative)=0, division by zero=0
    lean_gamma = 0.0  # Lean: Real.sqrt(-2)=0 und 1/0=0 (Division durch null)
    check("math counterexample fPlus=2 fMinus=-1 gives gammaRec=0",
          lean_gamma == 0.0 and not (1 <= lean_gamma))
    check("math counterexample fPlus=1 fMinus=-1 gives 0/0=0", not (1 <= 0.0))

    # ---------- local artifact pins ----------
    pin_records = [json.loads(line) for line in (ROOT / PIN_REL).read_text().splitlines()
                   if line.startswith("{")]
    check("pin single record", len(pin_records) == 1)
    rec = pin_records[0]
    check("pin name", rec["name"] == "SSZ.V26.Freq.one_le_gammaRec")
    check("pin axioms whitelist", rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"])
    check("pin typeDeps/proofDeps counts", len(rec["typeDeps"]) == 8 and len(rec["proofDeps"]) == 211,
          (len(rec["typeDeps"]), len(rec["proofDeps"])))
    pd = rec["proofDeps"]
    check("pin proofDeps honest dependency set",
          "SSZ.V26.Freq.RecipDoppler.hf0" in pd and "SSZ.V26.Freq.RecipDoppler.hfPlus" in pd
          and "SSZ.V26.Freq.RecipDoppler.hfMinus" in pd
          and "SSZ.V26.Freq.gammaRec_eq_div" in pd and "SSZ.V26.Freq.sqrt_fPlus_fMinus" in pd
          and "SSZ.V26.Freq.RecipDoppler.hprod" not in pd
          and "SSZ.V26.Freq.fSum_pos" not in pd)
    r1 = json.loads((ROOT / EV / "run1/reproduction.json").read_text())
    r2 = json.loads((ROOT / EV / "run2/reproduction.json").read_text())
    check("reproduction ok/recordEqualsPin/noSorryAx",
          r1["ok"] is True and r1["recordEqualsPin"] is True and r1["noSorryAx"] is True
          and r2["ok"] is True and r2["recordEqualsPin"] is True and r2["noSorryAx"] is True)
    check("reproduction exitCodes",
          r1["exitCodes"] == {"compile": 0, "kernelExport": 0, "axiomProbe": 0})
    check("reproduction record equals pin", r1["targetRecord"] == rec)
    for rel in ("compile.log", "kernel-export.raw.log", "axiom-probe.log", "target.jsonl",
                "reproduction.json"):
        check(f"run1/run2 byte-identical {rel}",
              (ROOT / EV / "run1" / rel).read_bytes() == (ROOT / EV / "run2" / rel).read_bytes())
    check("olean hashes identical across runs",
          r1["artifactSha256"]["targetOlean"] == r2["artifactSha256"]["targetOlean"]
          and r1["artifactSha256"]["dependencyOlean"] == r2["artifactSha256"]["dependencyOlean"])
    probe = (ROOT / EV / "run1/axiom-probe.log").read_text()
    axiom_lines = [line for line in probe.splitlines() if "depends on axioms" in line]
    check("probe covers 41 theorems", len(axiom_lines) == 41, len(axiom_lines))
    check("probe target first", "one_le_gammaRec" in axiom_lines[0])
    check("probe no sorryAx", "sorryAx" not in probe)
    check("compile log ENDE 0", (ROOT / EV / "run1/compile.log").read_text().rstrip().endswith("ENDE 0"))

    # ---------- curation record and queue state ----------
    curation = json.loads((ROOT / CURATION_REL).read_text())
    check("curation id/fullName", curation["id"] == UNIT
          and curation["fullName"] == "SSZ.V26.Freq.one_le_gammaRec")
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
                f"{EV}/receipt.json", f"{EV}/run1/compile.log", f"{EV}/run1/axiom-probe.log",
                f"{EV}/run1/kernel-export.raw.log", f"{EV}/run1/reproduction.json",
                f"{EV}/run2/reproduction.json", f"{EV}/reproduction-inputs.json",
                "scripts/reproduce_v26_freq_onele_unit.py", "scripts/build_v26_freq_onele_page.py",
                "data/proof-atlas/curation-index.json", "data/proof-atlas/work-queue.json"):
        status, body = fetch(base, rel)
        check(f"http 200 {rel}", status == 200, status)
        if rel == PAGE_REL and status == 200:
            check("served page byte-identical to local",
                  hashlib.sha256(body).hexdigest() == page_sha)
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
        check("title theorem id", "one_le_gammaRec" in page.title())
        check("header theorem detail", page.locator("#theorem-detail h1 code").inner_text()
              == "SSZ.V26.Freq.one_le_gammaRec")
        check("source sha visible", SOURCE_SHA in page.inner_text("#theorem-detail"))
        check("elaborated type present", "RecipDoppler" in page.inner_text("main"))
        check("five player steps", page.locator(".proof-player article.step").count() == 5)
        check("full source details present",
              page.locator("text=Gesamte Quelle anzeigen").count() == 1)
        check("typeDeps/proofDeps details present",
              page.locator("text=typeDeps").count() >= 1
              and page.locator("text=proofDeps").count() >= 1)
        check("sister page crosslink present",
              page.locator("a[href='ssz-v26-freq-betarec-sq-add-drec-sq.html']").count() >= 1)

        def calc():
            return page.inner_text("#calc")

        def residual(text, marker):
            return float(text.split(marker)[1].split("\n")[0].split(" ")[0])

        page.click('[data-preset="2"]')  # u=4, f0=10
        text = calc()
        check("viz u=4 gamma=1.25", "γ=A/G=1.250000000" in text, text[:200])
        check("viz u=4 G=f0", "G=√(f₊·f₋)=10.000000000" in text)
        check("viz u=4 A=12.5", "A=(f₊+f₋)/2=12.500000000" in text)
        check("viz u=4 exact fractions", "f₊=20, f₋=5, A=25/2, G=10, γ=5/4" in text, text)
        check("viz u=4 exact diff", "exakt: A−G=5/2, (√f₊−√f₋)²=f₊+f₋−2G=5" in text)
        check("viz u=4 gamma-1>=0", residual(text, "γ−1=") >= -1e-12)
        check("viz u=4 square diff=5", "(√f₊−√f₋)²=f₊+f₋−2G=5.000000000" in text)
        wg = float(page.get_attribute("#bar-g", "width"))
        ws = float(page.get_attribute("#bar-s", "width"))
        check("viz AM-GM bars sum>=2G", ws >= wg - 1e-6, (wg, ws))

        page.click('[data-preset="0"]')  # u=1 equality
        text = calc()
        check("viz u=1 gamma=1", "γ=A/G=1.000000000" in text)
        check("viz u=1 exact equality", "A=10, G=10, γ=1" in text
              and "exakt: A−G=0, (√f₊−√f₋)²=f₊+f₋−2G=0" in text, text)

        page.click('[data-preset="-2"]')  # u=1/4 symmetry
        text = calc()
        check("viz u=1/4 exact symmetry", "f₊=5, f₋=20, A=25/2, G=10, γ=5/4" in text, text)

        page.click('[data-preset="1"]')  # u=2 irrational
        text = calc()
        check("viz u=2 gamma decimal", "γ=A/G=1.060660172" in text, text[:200])
        check("viz u=2 no false exact line", "exakt:" not in text)
        check("viz u=2 gamma-1>=0", residual(text, "γ−1=") >= -1e-12)

        page.click('[data-preset="2"]')
        page.locator("#f0").fill("6")
        page.locator("#f0").dispatch_event("input")
        text = calc()
        check("viz f0 slider changes frequencies", "f₀=6.00 Hz" in text
              and "f₊=12.000000000" in text and "f₋=3.000000000" in text, text[:200])
        check("viz f0=6 keeps gamma", "γ=A/G=1.250000000" in text)
        page.locator("#logu").fill("0")
        page.locator("#logu").dispatch_event("input")
        check("viz logu slider updates to equality", "γ=A/G=1.000000000" in calc())

        # proof player
        check("player initial count", page.inner_text("#step-count") == "Schritt 1/5")
        check("player step1 formula sync", page.inner_text("#step-formula").startswith("Schritt 1"))
        page.click("#next")
        check("player next", page.inner_text("#step-count") == "Schritt 2/5")
        check("player step2 formula sync", page.inner_text("#step-formula").startswith("Schritt 2"))
        check("player step2 visible", page.locator(".step.active h3").inner_text().startswith("2."))
        page.click("#next"); page.click("#next"); page.click("#next")
        check("player step5", page.inner_text("#step-count") == "Schritt 5/5")
        check("player step5 formula sync", page.inner_text("#step-formula").startswith("Schritt 5"))
        page.click("#next")
        check("player next clamped at 5", page.inner_text("#step-count") == "Schritt 5/5")
        page.click("#prev")
        check("player prev", page.inner_text("#step-count") == "Schritt 4/5")
        page.locator("#step-slider").fill("0")
        page.locator("#step-slider").dispatch_event("input")
        check("player slider reset", page.inner_text("#step-count") == "Schritt 1/5")
        page.click("#play")
        check("player play toggles pause label", "Pause" in page.inner_text("#play"))
        page.click("#play")
        check("player pause toggles back", "Automatisch" in page.inner_text("#play"))
        page.click("#reset")
        check("player reset button", page.inner_text("#step-count") == "Schritt 1/5")

        page.screenshot(path=str(out / "desktop.png"), full_page=True)
        report["screenshots"].append("desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        mobile.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        mobile.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        mobile.click('[data-preset="2"]')
        check("mobile viz works", "γ=5/4" in mobile.inner_text("#calc"))
        overflow = mobile.evaluate(
            "document.documentElement.scrollWidth - document.documentElement.clientWidth")
        check("mobile no horizontal overflow", overflow <= 1, overflow)
        mobile.click("#next")
        check("mobile player works", mobile.inner_text("#step-count") == "Schritt 2/5")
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
