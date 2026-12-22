#!/usr/bin/env python3
"""QA for drec_pos-fca6caf990 and its individual positivity proof page.

Usage: python3 scripts/qa_v26_freq_drec_pos_page.py BASE_URL OUT_DIR [local|pre|post]

local expects an explicitly pending review/curation and an incomplete queue item so
that full browser QA can precede verified status. pre expects verified review,
publicEvidence=null and queue 13/14 with only publicly_reachable false; post expects
registered publicEvidence and a complete 14/14 queue item. Mathematical expectations
are computed independently, including exact rational arithmetic and actual Lean
negative-control artifacts.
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
UNIT = "drec_pos-fca6caf990"
PAGE_REL = "proofs/ssz-v26-freq-drec-pos.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/v26-freq-drec-pos.md"
GOLD_REL = "data/proof-atlas/review/v26-freq-drec-pos-principles.csv"
EV = "data/proof-atlas/evidence/v26_freq_drec_pos_b64ceaa0_0bf3722"
PIN_REL = "data/proof-atlas/kernel-exports/ssz_v26_freq_drec_pos.jsonl"
SOURCE_SHA = "b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82"
SOURCE_REL = "forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean"
BLOCK_SHA = "2a0e00055afb938be5d04f54f7329b16c42fb485d3bd7436005aa751224869fc"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fetch(base: str, rel: str) -> tuple[int, bytes]:
    try:
        with urllib.request.urlopen(f"{base}/{rel}", timeout=30) as response:
            return response.status, response.read()
    except urllib.error.HTTPError as error:
        return error.code, error.read()


def sqrt_fraction(value: Fraction) -> Fraction:
    n = math.isqrt(value.numerator)
    d = math.isqrt(value.denominator)
    assert n * n == value.numerator and d * d == value.denominator
    return Fraction(n, d)


def main() -> int:
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    public = base.startswith("https://")
    expect = sys.argv[3] if len(sys.argv) > 3 else ("post" if public else "local")
    assert expect in ("local", "pre", "post")
    assert not (public and expect == "local"), "pending local mode is not for public deployment"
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
    def drec(u: Fraction) -> Fraction:
        return 2 * sqrt_fraction(u) / (u + 1)

    expected = {
        Fraction(1): (Fraction(10), Fraction(10), Fraction(20), Fraction(20), Fraction(1)),
        Fraction(4): (Fraction(20), Fraction(5), Fraction(20), Fraction(25), Fraction(4, 5)),
        Fraction(1, 4): (Fraction(5), Fraction(20), Fraction(20), Fraction(25), Fraction(4, 5)),
        Fraction(16): (Fraction(40), Fraction(5, 2), Fraction(20), Fraction(85, 2), Fraction(8, 17)),
        Fraction(1, 16): (Fraction(5, 2), Fraction(40), Fraction(20), Fraction(85, 2), Fraction(8, 17)),
        Fraction(256): (Fraction(160), Fraction(5, 8), Fraction(20), Fraction(1285, 8), Fraction(32, 257)),
        Fraction(1, 256): (Fraction(5, 8), Fraction(160), Fraction(20), Fraction(1285, 8), Fraction(32, 257)),
    }
    for u, (want_fp, want_fm, want_num, want_sum, want_drec) in expected.items():
        fp, fm = 10 * sqrt_fraction(u), 10 / sqrt_fraction(u)
        check(f"math exact frequencies u={u}", (fp, fm) == (want_fp, want_fm)
              and fp * fm == 100 and fp / fm == u, (fp, fm))
        check(f"math exact numerator and sum u={u}", 2 * 10 == want_num
              and fp + fm == want_sum and want_num > 0 and want_sum > 0, fp + fm)
        check(f"math exact positive drec u={u}", drec(u) == want_drec == want_num / want_sum
              and want_drec > 0, drec(u))
        check(f"math optional sister product u={u}", want_drec * (want_sum / want_num) == 1)
    check("math irrational u=2 drec=2sqrt2/3",
          math.isclose(20 / (15 * math.sqrt(2)), 2 * math.sqrt(2) / 3,
                       rel_tol=0.0, abs_tol=1e-15))
    for u in (0.001, 0.25, 0.5, 2.0, 3.7, 16.0, 1000000.0):
        fp, fm = 7.5 * math.sqrt(u), 7.5 / math.sqrt(u)
        from_freq = 2 * 7.5 / (fp + fm)
        from_u = 2 * math.sqrt(u) / (u + 1)
        check(f"math positive drec additional u={u}", from_freq > 0 and from_u > 0, from_freq)
        check(f"math independent formulas agree u={u}", math.isclose(from_freq, from_u,
              rel_tol=1e-12, abs_tol=1e-12), (from_freq, from_u))
    check("math symmetry drec(u)=drec(1/u)", drec(Fraction(4)) == drec(Fraction(1, 4))
          == Fraction(4, 5) and drec(Fraction(256)) == drec(Fraction(1, 256)) == Fraction(32, 257))
    def frequency_drec(f0: Fraction) -> Fraction:
        fp, fm = 2 * f0, f0 / 2
        return 2 * f0 / (fp + fm)
    check("math drec independent of f0", frequency_drec(Fraction(3))
          == frequency_drec(Fraction(17)) == Fraction(4, 5))
    check("math extreme u approaches but never reaches zero",
          0 < drec(Fraction(1, 1000000)) < Fraction(1, 100)
          and 0 < drec(Fraction(1000000)) < Fraction(1, 100))
    check("math counterexample negative denominator gives negative drec", 4 / (-2 + -2) == -1 < 0)
    check("math totalized zero cases are not strictly positive", not (0 < 0) and 0 / 1 == 0)
    original_negative_f0 = 2 * math.sqrt(4) / (2 + 2)
    simplified_negative_f0 = 2 * -2 / (2 + 2)
    check("math negative f0 invalidates rewrite not original positivity",
          original_negative_f0 == 1 and simplified_negative_f0 == -1
          and original_negative_f0 != simplified_negative_f0 and original_negative_f0 > 0)

    # ---------- local artifact pins ----------
    pin_records = [json.loads(line) for line in (ROOT / PIN_REL).read_text().splitlines()
                   if line.startswith("{")]
    check("pin single record", len(pin_records) == 1)
    rec = pin_records[0]
    check("pin name", rec["name"] == "SSZ.V26.Freq.dRec_pos")
    check("pin axioms whitelist", rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"])
    check("pin elaborated type", "dRec" in rec["elaboratedType"]
          and "Real.instLT.lt 0" in rec["elaboratedType"], rec["elaboratedType"])
    check("pin typeDeps/proofDeps counts", len(rec["typeDeps"]) == 8 and len(rec["proofDeps"]) == 153,
          (len(rec["typeDeps"]), len(rec["proofDeps"])))
    pd = set(rec["proofDeps"])
    check("pin component proofDeps", {
        "SSZ.V26.Freq.dRec_eq_div", "div_pos", "SSZ.V26.Freq.fSum_pos",
        "SSZ.V26.Freq.RecipDoppler.hf0"} <= pd)
    check("pin honest non-direct hypotheses", not {
        "SSZ.V26.Freq.RecipDoppler.hfPlus", "SSZ.V26.Freq.RecipDoppler.hfMinus",
        "SSZ.V26.Freq.RecipDoppler.hprod", "SSZ.V26.Freq.sqrt_fPlus_fMinus",
        "SSZ.V26.Freq.one_le_gammaRec", "SSZ.V26.Freq.gammaRec_pos",
        "SSZ.V26.Freq.dRec_eq_inv_gammaRec"} & pd)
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
    check("probe target first", "dRec_pos" in axiom_lines[0])
    check("probe no sorryAx", "sorryAx" not in probe)
    check("compile log ENDE 0", (ROOT / EV / "run1/compile.log").read_text().rstrip().endswith("ENDE 0"))
    controls_dir = ROOT / EV / "negative-controls"
    nc1 = json.loads((controls_dir / "run1/reproduction.json").read_text())
    nc2 = json.loads((controls_dir / "run2/reproduction.json").read_text())
    nc_inputs = json.loads((controls_dir / "reproduction-inputs.json").read_text())
    check("negative controls actual Lean compile exit zero", nc1["ok"] is True
          and nc1["exitCodes"] == {"directDependencyCompile": 0, "targetCompile": 0,
                                   "negativeControlsCompile": 0})
    check("negative controls sixteen actual examples", nc1["axiomProbe"]["coveredCount"] == 16
          and len(nc1["examples"]) == 16 and set(nc_inputs["controls"]["expectedExamples"]) == set(nc1["examples"]))
    check("negative controls no sorryAx and axiom whitelist", nc1["noSorryAx"] is True
          and nc1["axiomProbe"]["noSorryAx"] is True
          and set(nc1["axiomProbe"]["allowedAxioms"]) == {"Classical.choice", "Quot.sound", "propext"}
          and "sorryAx" not in (controls_dir / "run1/compile.log").read_text())
    check("negative controls fixed source hash", sha(ROOT / nc_inputs["controls"]["path"])
          == nc_inputs["controls"]["sha256"] == nc1["controlsSha256"])
    check("negative controls runs byte-identical",
          all((controls_dir / "run1" / rel).read_bytes() == (controls_dir / "run2" / rel).read_bytes()
              for rel in ("compile.log", "reproduction.json"))
          and nc1["artifactSha256"]["controlsOlean"] == nc2["artifactSha256"]["controlsOlean"])
    failed_dependency = controls_dir / "failed-run1-dependency-pin/compile.log"
    failed_wrap = controls_dir / "failed-run2-axiom-line-wrap/compile.log"
    check("negative controls both failed attempts preserved", failed_dependency.is_file()
          and "unknown module prefix" in failed_dependency.read_text()
          and failed_wrap.is_file() and "unparseable" not in failed_wrap.read_text()
          and nc_inputs.get("revision") == 3 and nc_inputs.get("correction", {}).get("previousInputsSha256"))
    history = json.loads((ROOT / EV / "history-verification.json").read_text())
    check("history three revisions byte-identical", history["allByteIdentical"] is True
          and len(history["results"]) == 3
          and all(item["byteIdenticalToE033990"] for item in history["results"]))
    check("history block hash", all(item["blockSha256"] == BLOCK_SHA
          and item["blockBytes"] == 108 for item in history["results"]))
    snapshot_ok = len(history.get("snapshots", [])) == 3
    for snapshot in history.get("snapshots", []):
        raw = (ROOT / snapshot["path"]).read_bytes()
        block = b"".join(raw.splitlines(keepends=True)[92:95])
        snapshot_ok = snapshot_ok and sha(ROOT / snapshot["path"]) == snapshot["sha256"] \
            and len(raw) == snapshot["bytes"] \
            and hashlib.sha256(block).hexdigest() == snapshot["blockSha256"] == BLOCK_SHA \
            and len(block) == 108
    check("history snapshots hash and block verified", snapshot_ok)
    source_path = ROOT.parent / "beweise-repo" / SOURCE_REL
    source = source_path.read_text()
    check("source hash and target lines", sha(source_path) == SOURCE_SHA
          and source.splitlines()[92:95] == [
              "theorem dRec_pos : 0 < dRec R := by",
              "  rw [dRec_eq_div R]",
              "  exact div_pos (by linarith [R.hf0]) (fSum_pos R)"])
    page_text = (ROOT / PAGE_REL).read_text()
    blocks = re.findall(r"<details><summary>Gesamte Quelle anzeigen</summary><pre>(.*?)</pre></details>",
                        page_text, re.S)
    check("embedded full source byte-exact", len(blocks) == 1 and html.unescape(blocks[0]) == source)

    # ---------- curation record and queue state ----------
    curation = json.loads((ROOT / CURATION_REL).read_text())
    check("curation id/fullName", curation["id"] == UNIT
          and curation["fullName"] == "SSZ.V26.Freq.dRec_pos")
    check("curation source hashes", curation["fullSourceSha256"] == SOURCE_SHA
          and curation["sourceHash"] == SOURCE_SHA[:16])
    expected_review_status = "pending" if expect == "local" else "verified"
    check("curation review schema 2 and mode status", curation["review"]["schemaVersion"] == 2
          and curation["review"]["status"] == expected_review_status)
    check("curation derivationVerifiedScope non-empty",
          isinstance(curation.get("derivationVerifiedScope"), str)
          and bool(curation["derivationVerifiedScope"].strip()))
    check("curation derivationVerified matches mode",
          curation.get("derivationVerified") is (expect != "local"))
    audit = curation.get("integrityAudit", {})
    expected_open_findings = ["F2-full-local-QA"] if expect == "local" else []
    check("curation integrityAudit complete for mode",
          audit.get("schemaVersion") == 1 and audit.get("status") == expected_review_status
          and audit.get("openFindings") == expected_open_findings
          and audit.get("policy") == "docs/SCIENTIFIC_INTEGRITY.md"
          and audit.get("report") == REVIEW_REL and audit.get("goldSet") == GOLD_REL
          and bool(audit.get("auditor", "").strip()) and bool(audit.get("checkedAt", "").strip()))
    check("curation detailPage/player/visualization anchors",
          curation["detailPage"]["path"] == PAGE_REL and curation["detailPage"]["anchor"] == "theorem-detail"
          and curation["proofPlayer"]["anchor"] == "proof-player"
          and curation["visualization"]["anchor"] == "visualization")
    queue = json.loads((ROOT / "data/proof-atlas/queue-items.json").read_text())
    items = queue["items"] if isinstance(queue, dict) and "items" in queue else queue
    item = next((it for it in items if it.get("id") == UNIT), None)
    check("queue unit present", item is not None, UNIT)
    assert item is not None, f"queue unit missing: {UNIT}"
    flags = item["fields"]
    if expect == "post":
        check("public queue item complete 14/14", item["complete"] is True
              and all(flags.values()) and item["nextActions"] == [], flags)
        pe = curation.get("publicEvidence")
        check("public publicEvidence registered", isinstance(pe, dict)
              and pe.get("httpStatus") == 200 and pe.get("contentSha256") == page_sha
              and pe.get("sourceHash") == SOURCE_SHA[:16], pe)
    elif expect == "pre":
        check("pre-deploy publicEvidence null", curation.get("publicEvidence") is None)
        expected_flags = {k: (k != "publicly_reachable") for k in flags}
        check("pre-deploy queue 13/14 only publicly_reachable open",
              flags == expected_flags and item["complete"] is False, flags)
    else:
        check("local pending publicEvidence null", curation.get("publicEvidence") is None)
        check("local pending queue incomplete and not public", item["complete"] is False
              and flags.get("publicly_reachable") is False, flags)

    # ---------- HTTP artifact availability ----------
    for rel in (PAGE_REL, PIN_REL, CURATION_REL, REVIEW_REL, GOLD_REL,
                f"{EV}/receipt.json", f"{EV}/history-verification.json",
                f"{EV}/history/README.md",
                f"{EV}/history/e033990.DynamicReciprocalFrequencyReconstruction.lean",
                f"{EV}/history/2dc7467.DynamicReciprocalFrequencyReconstruction.lean",
                f"{EV}/history/0bf3722.DynamicReciprocalFrequencyReconstruction.lean",
                f"{EV}/run1/compile.log", f"{EV}/run1/axiom-probe.log",
                f"{EV}/run1/kernel-export.raw.log", f"{EV}/run1/reproduction.json",
                f"{EV}/run1/target.jsonl", f"{EV}/run2/reproduction.json",
                f"{EV}/reproduction-inputs.json",
                f"{EV}/negative-controls/NegativeControls.lean",
                f"{EV}/negative-controls/reproduction-inputs.json",
                f"{EV}/negative-controls/run1/compile.log",
                f"{EV}/negative-controls/run1/reproduction.json",
                f"{EV}/negative-controls/run2/reproduction.json",
                f"{EV}/negative-controls/failed-run1-dependency-pin/compile.log",
                f"{EV}/negative-controls/failed-run2-axiom-line-wrap/compile.log",
                "scripts/reproduce_v26_freq_drec_pos_unit.py",
                "scripts/reproduce_v26_freq_drec_pos_negative_controls.py",
                "scripts/build_v26_freq_drec_pos_page.py",
                "scripts/qa_v26_freq_drec_pos_page.py",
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
        browser = p.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"), headless=True, args=["--no-sandbox"])
        page = browser.new_page(viewport={"width": 1280, "height": 900})
        page.on("console", lambda m: report["consoleErrors"].append(m.text) if m.type == "error" else None)
        page.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        page.on("response", lambda r: report["responseErrors"].append(f"{r.status} {r.url}") if r.status >= 400 else None)
        page.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        check("title theorem id", "dRec_pos" in page.title())
        check("header theorem detail", page.locator("#theorem-detail h1 code").inner_text() == "SSZ.V26.Freq.dRec_pos")
        check("source sha visible", SOURCE_SHA in page.inner_text("#theorem-detail"))
        check("elaborated type present", "Real.instLT.lt" in page.inner_text("main"))
        check("three honest player steps", page.locator(".proof-player article.step").count() == 3)
        check("full source details present", page.locator("text=Gesamte Quelle anzeigen").count() == 1)
        check("typeDeps/proofDeps details present", page.locator("text=typeDeps").count() >= 1 and page.locator("text=proofDeps").count() >= 1)
        check("sister page crosslinks present", page.locator("a[href='ssz-v26-freq-gammarec-pos.html']").count() >= 1
              and page.locator("a[href='ssz-v26-freq-drec-eq-inv-gammarec.html']").count() >= 1)
        check("counterexamples and negative-f0 distinction present", "Gegenbeispiele" in page.inner_text("main")
              and "Negatives f₀" in page.inner_text("main") and "dRec_eq_div" in page.inner_text("main"))
        check("open zero endpoint marker present", page.locator("#zero-bound").count() == 1
              and page.get_attribute("#zero-bound", "cx") == "70")
        check("sister check default off", not page.locator("#sister-check").is_checked()
              and page.locator("#sister-calc").is_hidden() and page.inner_text("#sister-calc") == "")
        def calc(): return page.inner_text("#calc")
        page.click('[data-preset="2"]')
        text = calc()
        check("viz u=4 positive numerator", "N(Frequenzen)=2f₀=20.000000000 > 0: true" in text, text)
        check("viz u=4 positive sum", "S(Frequenzen)=f₊+f₋=25.000000000 > 0: true" in text)
        check("viz u=4 drec from frequencies", "D(Frequenzen)=N/S=0.800000000 > 0: true" in text)
        check("viz u=4 drec from u", "D(u)=2√u/(u+1)=0.800000000" in text)
        check("viz u=4 exact values", "exakt: N=20, S=25, D=4/5 > 0" in text, text)
        check("viz u=4 div_pos and open zero", "div_pos: 0<N und 0<S ⇒ 0<D: true" in text
              and "Endpunkt 0 erreicht: false" in text)
        numerator_width = float(page.get_attribute("#numerator-bar", "width"))
        denominator_width = float(page.get_attribute("#denominator-bar", "width"))
        check("viz positive bars with numerator less than sum", 0 < numerator_width < denominator_width,
              (numerator_width, denominator_width))
        cx = float(page.get_attribute("#drec-point", "cx"))
        expected_x = 70 + 440 * 0.8 / 1.8
        check("viz drec point and positive distance", abs(cx - expected_x) < 1e-6
              and page.get_attribute("#positive-distance-line", "x1") == "70"
              and float(page.get_attribute("#positive-distance-line", "x2")) == cx, cx)
        page.locator("#sister-check").check()
        check("viz optional sister check on", page.locator("#sister-calc").is_visible()
              and "D·γ=1.000000000000" in page.inner_text("#sister-calc")
              and "not used by dRec_pos" in page.inner_text("#sister-calc")
              and "keine Lean-Ausführung" in page.inner_text("#sister-calc")
              and "Verwendet gammaRec_pos" not in page.inner_text("#sister-calc"), page.inner_text("#sister-calc"))
        page.locator("#sister-check").uncheck()
        check("viz optional sister check off again", page.locator("#sister-calc").is_hidden())
        page.click('[data-preset="1"]')
        check("viz u=2 irrational decimal without false exact line", "D(Frequenzen)=N/S=0.942809042 > 0: true" in calc()
              and "exakt:" not in calc(), calc())
        page.click('[data-preset="0"]');check("viz u=1 exact", "exakt: N=20, S=20, D=1 > 0" in calc(), calc())
        page.click('[data-preset="-2"]');check("viz u=1/4 exact symmetry", "exakt: N=20, S=25, D=4/5 > 0" in calc(), calc())
        page.click('[data-preset="4"]');check("viz u=16 exact", "exakt: N=20, S=85/2, D=8/17 > 0" in calc(), calc())
        page.click('[data-preset="-4"]');check("viz u=1/16 exact symmetry", "exakt: N=20, S=85/2, D=8/17 > 0" in calc(), calc())
        page.click('[data-preset="8"]');check("viz u=256 exact", "exakt: N=20, S=1285/8, D=32/257 > 0" in calc(), calc())
        page.click('[data-preset="-8"]');check("viz u=1/256 exact symmetry", "exakt: N=20, S=1285/8, D=32/257 > 0" in calc(), calc())
        page.click('[data-preset="2"]');page.locator("#f0").fill("6");page.locator("#f0").dispatch_event("input")
        text = calc()
        check("viz f0 slider changes frequencies numerator and sum", "f₀=6.00 Hz" in text
              and "f₊=12.000000000" in text and "f₋=3.000000000" in text
              and "N(Frequenzen)=2f₀=12.000000000 > 0: true" in text
              and "S(Frequenzen)=f₊+f₋=15.000000000 > 0: true" in text, text)
        check("viz f0=6 keeps drec and exact ratio", "D(Frequenzen)=N/S=0.800000000 > 0: true" in text
              and "exakt: N=12, S=15, D=4/5 > 0" in text)
        page.locator("#f0").fill("6.5");page.locator("#f0").dispatch_event("input")
        check("viz noninteger f0 has no false exact rational line", "D(Frequenzen)=N/S=0.800000000 > 0: true" in calc()
              and "exakt:" not in calc(), calc())
        page.click('[data-preset="0"]')
        check("viz preset resets f0 and logu", "f₀=10.00 Hz" in calc()
              and "exakt: N=20, S=20, D=1 > 0" in calc())
        check("player initial count", page.inner_text("#step-count") == "Schritt 1/3")
        check("player step1 formula sync", page.inner_text("#step-formula").startswith("Schritt 1"))
        page.click("#next");check("player next", page.inner_text("#step-count") == "Schritt 2/3")
        check("player step2 formula sync", page.inner_text("#step-formula").startswith("Schritt 2"))
        check("player step2 visible", page.locator(".step.active h3").inner_text().startswith("2."))
        page.click("#next");check("player step3", page.inner_text("#step-count") == "Schritt 3/3")
        check("player step3 formula sync", page.inner_text("#step-formula").startswith("Schritt 3"))
        page.click("#next");check("player next clamped at 3", page.inner_text("#step-count") == "Schritt 3/3")
        page.click("#prev");check("player prev", page.inner_text("#step-count") == "Schritt 2/3")
        page.locator("#step-slider").fill("0");page.locator("#step-slider").dispatch_event("input")
        check("player slider reset", page.inner_text("#step-count") == "Schritt 1/3")
        page.click("#play");check("player play toggles pause label", "Pause" in page.inner_text("#play"))
        page.click("#play");check("player pause toggles back", "Automatisch" in page.inner_text("#play"))
        page.click("#reset");check("player reset button", page.inner_text("#step-count") == "Schritt 1/3")
        page.screenshot(path=str(out / "desktop.png"), full_page=True);report["screenshots"].append("desktop.png")
        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        mobile.on("console", lambda m: report["consoleErrors"].append(m.text) if m.type == "error" else None)
        mobile.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        mobile.on("response", lambda r: report["responseErrors"].append(f"{r.status} {r.url}") if r.status >= 400 else None)
        mobile.goto(f"{base}/{PAGE_REL}", wait_until="networkidle");mobile.click('[data-preset="-8"]')
        check("mobile viz works", "exakt: N=20, S=1285/8, D=32/257 > 0" in mobile.inner_text("#calc"))
        overflow = mobile.evaluate("document.documentElement.scrollWidth - document.documentElement.clientWidth")
        check("mobile no horizontal overflow", overflow <= 1, overflow)
        mobile.click("#next");check("mobile player works", mobile.inner_text("#step-count") == "Schritt 2/3")
        mobile.screenshot(path=str(out / "mobile.png"), full_page=True);report["screenshots"].append("mobile.png")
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
