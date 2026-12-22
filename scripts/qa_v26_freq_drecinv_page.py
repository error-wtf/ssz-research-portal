#!/usr/bin/env python3
"""QA for unit drec_eq_inv_gammarec-055236f1fb and its D = 1/gamma proof page.

Usage: python3 scripts/qa_v26_freq_drecinv_page.py BASE_URL OUT_DIR [pre|post]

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
UNIT = "drec_eq_inv_gammarec-055236f1fb"
PAGE_REL = "proofs/ssz-v26-freq-drec-eq-inv-gammarec.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/v26-freq-drecinv.md"
GOLD_REL = "data/proof-atlas/review/v26-freq-drecinv-principles.csv"
EV = "data/proof-atlas/evidence/v26_freq_drecinv_b64ceaa0_0bf3722"
PIN_REL = "data/proof-atlas/kernel-exports/ssz_v26_freq_drec_eq_inv_gammarec.jsonl"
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

    # ---------- independent mathematical expectations (D = 1/gamma) ----------
    def expected(u, f0):
        fp, fm = f0 * math.sqrt(u), f0 / math.sqrt(u)
        gamma = (fp + fm) / (2 * math.sqrt(fp * fm))
        d = 2 * math.sqrt(fp * fm) / (fp + fm)
        return fp, fm, gamma, d

    fp, fm, gamma, d = expected(4.0, 10.0)
    check("math u=4 frequencies", (fp, fm) == (20.0, 5.0), (fp, fm))
    check("math u=4 gamma=5/4", gamma == 1.25, gamma)
    check("math u=4 D=4/5", d == 0.8, d)
    check("math u=4 product=1", gamma * d == 1.0)
    check("math u=4 D=1/gamma", d == 1 / gamma)
    _fp, _fm, gamma2, d2 = expected(2.0, 10.0)
    check("math u=2 gamma=3sqrt2/4", abs(gamma2 - 3 * math.sqrt(2) / 4) < 1e-15, gamma2)
    check("math u=2 D=2sqrt2/3", abs(d2 - 2 * math.sqrt(2) / 3) < 1e-15, d2)
    check("math u=2 product=1", abs(gamma2 * d2 - 1) < 1e-15)
    _fp, _fm, gamma_q, d_q = expected(0.25, 10.0)
    check("math symmetry u and 1/u", abs(gamma_q - gamma) < 1e-15 and abs(d_q - d) < 1e-15)
    for u in (1.0, 2.0, 4.0, 0.25, 0.5, 3.7, 16.0):
        _fp, _fm, g, dd = expected(u, 7.5)
        check(f"math product=1 u={u}", abs(g * dd - 1) < 1e-12, g * dd)
        check(f"math D=1/gamma u={u}", abs(dd - 1 / g) < 1e-12)
        check(f"math gamma formula u={u}", abs(g - (u + 1) / (2 * math.sqrt(u))) < 1e-12)
        check(f"math D formula u={u}", abs(dd - 2 * math.sqrt(u) / (u + 1)) < 1e-12)
    _fp, _fm, g1, d1 = expected(1.0, 10.0)
    check("math u=1 gamma=D=1", g1 == 1.0 and d1 == 1.0)
    # f0-independence: gamma and D depend only on u
    _fp, _fm, g_a, d_a = expected(4.0, 3.0)
    _fp, _fm, g_b, d_b = expected(4.0, 17.0)
    check("math gamma/D independent of f0", g_a == g_b and d_a == d_b)
    # Lean-semantics degeneration: Real.sqrt(negative)=0, x/0=0
    lean_sqrt = 0.0  # Real.sqrt(-2)
    lean_d = 2 * lean_sqrt / (2 + (-1))
    lean_gamma = 0.0  # (2 + (-1)) / (2 * 0) = 1/0 = 0 in Lean
    lean_inv_gamma = 0.0  # 1/0 = 0 in Lean
    check("math degeneration fPlus=2 fMinus=-1 gives D=0 and 1/gamma=0",
          lean_d == 0.0 and lean_inv_gamma == 0.0 and lean_gamma == 0.0)

    # ---------- local artifact pins ----------
    pin_records = [json.loads(line) for line in (ROOT / PIN_REL).read_text().splitlines()
                   if line.startswith("{")]
    check("pin single record", len(pin_records) == 1)
    rec = pin_records[0]
    check("pin name", rec["name"] == "SSZ.V26.Freq.dRec_eq_inv_gammaRec")
    check("pin axioms whitelist", rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"])
    check("pin typeDeps/proofDeps counts", len(rec["typeDeps"]) == 12 and len(rec["proofDeps"]) == 125,
          (len(rec["typeDeps"]), len(rec["proofDeps"])))
    pd = rec["proofDeps"]
    check("pin proofDeps honest dependency set",
          "SSZ.V26.Freq.RecipDoppler.hf0" in pd and "SSZ.V26.Freq.fSum_pos" in pd
          and "SSZ.V26.Freq.gammaRec_eq_div" in pd and "SSZ.V26.Freq.dRec_eq_div" in pd
          and "SSZ.V26.Freq.RecipDoppler.hfPlus" not in pd
          and "SSZ.V26.Freq.RecipDoppler.hfMinus" not in pd
          and "SSZ.V26.Freq.RecipDoppler.hprod" not in pd
          and "SSZ.V26.Freq.sqrt_fPlus_fMinus" not in pd)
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
    check("probe target first", "dRec_eq_inv_gammaRec" in axiom_lines[0])
    check("probe no sorryAx", "sorryAx" not in probe)
    check("compile log ENDE 0", (ROOT / EV / "run1/compile.log").read_text().rstrip().endswith("ENDE 0"))

    # ---------- curation record and queue state ----------
    curation = json.loads((ROOT / CURATION_REL).read_text())
    check("curation id/fullName", curation["id"] == UNIT
          and curation["fullName"] == "SSZ.V26.Freq.dRec_eq_inv_gammaRec")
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
                "scripts/reproduce_v26_freq_drecinv_unit.py", "scripts/build_v26_freq_drecinv_page.py",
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
        check("title theorem id", "dRec_eq_inv_gammaRec" in page.title())
        check("header theorem detail", page.locator("#theorem-detail h1 code").inner_text()
              == "SSZ.V26.Freq.dRec_eq_inv_gammaRec")
        check("source sha visible", SOURCE_SHA in page.inner_text("#theorem-detail"))
        check("elaborated type present", "RecipDoppler" in page.inner_text("main"))
        check("four player steps (honest short proof)",
              page.locator(".proof-player article.step").count() == 4)
        check("full source details present",
              page.locator("text=Gesamte Quelle anzeigen").count() == 1)
        check("typeDeps/proofDeps details present",
              page.locator("text=typeDeps").count() >= 1
              and page.locator("text=proofDeps").count() >= 1)
        check("sister page crosslinks present",
              page.locator("a[href='ssz-v26-freq-one-le-gammarec.html']").count() >= 1
              and page.locator("a[href='ssz-v26-freq-betarec-sq-add-drec-sq.html']").count() >= 1)
        check("degeneration analysis present (no fabricated counterexamples)",
              "Degenerierte Fälle" in page.inner_text("main")
              and "nicht" in page.inner_text("main"))

        def calc():
            return page.inner_text("#calc")

        def residual(text, marker):
            return float(text.split(marker)[1].split("\n")[0].split(" ")[0])

        page.click('[data-preset="2"]')  # u=4, f0=10
        text = calc()
        check("viz u=4 gamma=1.25", "=1.250000000" in text, text[:200])
        check("viz u=4 D=0.8", "D=2√(f₊·f₋)/(f₊+f₋)=0.800000000" in text)
        check("viz u=4 exact fractions", "γ=5/4, D=4/5" in text, text)
        check("viz u=4 exact product", "exakt: γ·D=1, 1/γ=4/5" in text)
        check("viz u=4 residual ~0", abs(residual(text, "Residuum γ·D−1=")) < 1e-9)
        check("viz u=4 1/gamma equals D", "1/γ=0.800000000" in text)
        check("viz hyperbola path drawn", len(page.get_attribute("#hyperbola", "d")) > 100)
        cx = float(page.get_attribute("#point", "cx"))
        cy = float(page.get_attribute("#point", "cy"))
        check("viz point inside chart", 70 <= cx <= 490 and 40 <= cy <= 340, (cx, cy))

        page.click('[data-preset="0"]')  # u=1
        text = calc()
        check("viz u=1 gamma=D=1", "γ=1, D=1" in text and "exakt: γ·D=1, 1/γ=1" in text, text)

        page.click('[data-preset="-2"]')  # u=1/4 symmetry
        text = calc()
        check("viz u=1/4 exact symmetry", "f₊=5, f₋=20, γ=5/4, D=4/5" in text, text)

        page.click('[data-preset="1"]')  # u=2 irrational
        text = calc()
        check("viz u=2 gamma decimal", "=1.060660172" in text, text[:200])
        check("viz u=2 D decimal", "D=2√(f₊·f₋)/(f₊+f₋)=0.942809042" in text)
        check("viz u=2 no false exact line", "exakt:" not in text)
        check("viz u=2 residual ~0", abs(residual(text, "Residuum γ·D−1=")) < 1e-9)

        page.click('[data-preset="2"]')
        page.locator("#f0").fill("6")
        page.locator("#f0").dispatch_event("input")
        text = calc()
        check("viz f0 slider changes frequencies", "f₀=6.00 Hz" in text
              and "f₊=12.000000000" in text and "f₋=3.000000000" in text, text[:200])
        check("viz gamma/D independent of f0", "=1.250000000" in text
              and "D=2√(f₊·f₋)/(f₊+f₋)=0.800000000" in text)
        page.locator("#logu").fill("0")
        page.locator("#logu").dispatch_event("input")
        check("viz logu slider updates to u=1", "γ=1, D=1" in calc())

        # proof player (4 steps)
        check("player initial count", page.inner_text("#step-count") == "Schritt 1/4")
        check("player step1 formula sync", page.inner_text("#step-formula").startswith("Schritt 1"))
        page.click("#next")
        check("player next", page.inner_text("#step-count") == "Schritt 2/4")
        check("player step2 formula sync", page.inner_text("#step-formula").startswith("Schritt 2"))
        check("player step2 visible", page.locator(".step.active h3").inner_text().startswith("2."))
        page.click("#next"); page.click("#next")
        check("player step4", page.inner_text("#step-count") == "Schritt 4/4")
        check("player step4 formula sync", page.inner_text("#step-formula").startswith("Schritt 4"))
        page.click("#next")
        check("player next clamped at 4", page.inner_text("#step-count") == "Schritt 4/4")
        page.click("#prev")
        check("player prev", page.inner_text("#step-count") == "Schritt 3/4")
        page.locator("#step-slider").fill("0")
        page.locator("#step-slider").dispatch_event("input")
        check("player slider reset", page.inner_text("#step-count") == "Schritt 1/4")
        page.click("#play")
        check("player play toggles pause label", "Pause" in page.inner_text("#play"))
        page.click("#play")
        check("player pause toggles back", "Automatisch" in page.inner_text("#play"))
        page.click("#reset")
        check("player reset button", page.inner_text("#step-count") == "Schritt 1/4")

        page.screenshot(path=str(out / "desktop.png"), full_page=True)
        report["screenshots"].append("desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        mobile.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        mobile.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        mobile.click('[data-preset="2"]')
        check("mobile viz works", "γ=5/4, D=4/5" in mobile.inner_text("#calc"))
        overflow = mobile.evaluate(
            "document.documentElement.scrollWidth - document.documentElement.clientWidth")
        check("mobile no horizontal overflow", overflow <= 1, overflow)
        mobile.click("#next")
        check("mobile player works", mobile.inner_text("#step-count") == "Schritt 2/4")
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
