#!/usr/bin/env python3
"""QA for ratio_eq-a440f61fa6 and its individual positivity proof page.

Usage: python3 scripts/qa_v26_freq_ratio_eq_page.py BASE_URL OUT_DIR [local|pre|post]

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
UNIT = "ratio_eq-a440f61fa6"
PAGE_REL = "proofs/ssz-v26-freq-ratio-eq.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/v26-freq-ratio-eq.md"
GOLD_REL = "data/proof-atlas/review/v26-freq-ratio-eq-principles.csv"
EV = "data/proof-atlas/evidence/v26_freq_ratio_eq_b64ceaa0_0bf3722"
PIN_REL = "data/proof-atlas/kernel-exports/ssz_v26_freq_ratio_eq.jsonl"
SOURCE_SHA = "b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82"
SOURCE_REL = "forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean"
BLOCK_SHA = "e1ed2d95bf6d5fbd513f5667f4cbf4bfb764eba8346ba97b7276501a68bcddd3"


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
    expected = {
        Fraction(1): (Fraction(0), Fraction(1), Fraction(1), Fraction(1)),
        Fraction(2): (Fraction(1, 3), Fraction(4, 3), Fraction(2, 3), Fraction(2)),
        Fraction(4): (Fraction(3, 5), Fraction(8, 5), Fraction(2, 5), Fraction(4)),
        Fraction(1, 4): (Fraction(-3, 5), Fraction(2, 5), Fraction(8, 5), Fraction(1, 4)),
        Fraction(16): (Fraction(15, 17), Fraction(32, 17), Fraction(2, 17), Fraction(16)),
        Fraction(1, 16): (Fraction(-15, 17), Fraction(2, 17), Fraction(32, 17), Fraction(1, 16)),
        Fraction(256): (Fraction(255, 257), Fraction(512, 257), Fraction(2, 257), Fraction(256)),
        Fraction(1, 256): (Fraction(-255, 257), Fraction(2, 257), Fraction(512, 257), Fraction(1, 256)),
    }
    for u, (want_beta, want_num, want_den, want_ratio) in expected.items():
        beta = (u - 1) / (u + 1)
        num, den = 1 + beta, 1 - beta
        check(f"math exact beta u={u}", beta == want_beta == (u - 1) / (u + 1), beta)
        check(f"math exact summands u={u}", num == want_num == 2 * u / (u + 1)
              and den == want_den == 2 / (u + 1) and num > 0 and den > 0, (num, den))
        check(f"math exact ratio u={u}", num / den == want_ratio == u and want_ratio > 0, num / den)
    for u in (0.001, 0.25, 0.5, 2.0, 3.7, 16.0, 1000000.0):
        f0 = 7.5
        fp, fm = f0 * math.sqrt(u), f0 / math.sqrt(u)
        beta = (fp - fm) / (fp + fm)
        num, den = 1 + beta, 1 - beta
        from_freq, direct, from_u = num / den, fp / fm, u
        check(f"math positive ratio additional u={u}", num > 0 and den > 0 and from_freq > 0
              and -1 < beta < 1, (beta, num, den))
        check(f"math independent formulas agree u={u}", math.isclose(from_freq, direct,
              rel_tol=1e-9, abs_tol=1e-9) and math.isclose(from_freq, from_u,
              rel_tol=1e-9, abs_tol=1e-9), (from_freq, direct, from_u))
    def ratio_at_scale(f0: Fraction) -> Fraction:
        u = Fraction(4)
        fp, fm = f0 * 2, f0 / 2
        beta = (fp - fm) / (fp + fm)
        return (1 + beta) / (1 - beta)
    check("math ratio independent of scale", ratio_at_scale(Fraction(3))
          == ratio_at_scale(Fraction(17)) == Fraction(4))
    check("math extreme ratios stay positive and beta inside open interval",
          0 < expected[Fraction(1, 256)][3] < 1 and expected[Fraction(256)][3] > 1
          and -1 < expected[Fraction(1, 256)][0] < 1 and -1 < expected[Fraction(256)][0] < 1)
    def lean_div(n, d):
        return Fraction(0) if d == 0 else Fraction(n, d)
    beta_zero_sum = lean_div(2, 0)
    left_zero_sum = lean_div(1 + beta_zero_sum, 1 - beta_zero_sum)
    right_zero_sum = lean_div(1, -1)
    check("math zero sum is actual counterexample", beta_zero_sum == 0
          and left_zero_sum == 1 and right_zero_sum == -1 and left_zero_sum != right_zero_sum)
    beta_zero_both = lean_div(0, 0)
    left_zero_both = lean_div(1 + beta_zero_both, 1 - beta_zero_both)
    right_zero_both = lean_div(0, 0)
    check("math zero both is actual counterexample", left_zero_both == 1
          and right_zero_both == 0 and left_zero_both != right_zero_both)
    beta_zero_minus = lean_div(2, 2)
    left_zero_minus = lean_div(1 + beta_zero_minus, 1 - beta_zero_minus)
    right_zero_minus = lean_div(2, 0)
    check("math zero minus is masked totalization not counterexample",
          left_zero_minus == right_zero_minus == 0 and not (0 < 0))

    # ---------- local artifact pins ----------
    pin_records = [json.loads(line) for line in (ROOT / PIN_REL).read_text().splitlines()
                   if line.startswith("{")]
    check("pin single record", len(pin_records) == 1)
    rec = pin_records[0]
    check("pin name", rec["name"] == "SSZ.V26.Freq.ratio_eq")
    check("pin axioms whitelist", rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"])
    check("pin elaborated type", "betaRec" in rec["elaboratedType"]
          and "instHDiv.hDiv" in rec["elaboratedType"], rec["elaboratedType"])
    check("pin typeDeps/proofDeps counts", len(rec["typeDeps"]) == 19 and len(rec["proofDeps"]) == 199,
          (len(rec["typeDeps"]), len(rec["proofDeps"])))
    pd = set(rec["proofDeps"])
    check("pin component proofDeps", {
        "SSZ.V26.Freq.fSum_pos", "SSZ.V26.Freq.betaRec", "SSZ.V26.Freq.RecipDoppler.hfMinus",
        "ne_of_gt", "Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq", "Mathlib.Tactic.Ring.of_eq"} <= pd)
    check("pin honest non-direct hypotheses", not {
        "SSZ.V26.Freq.ratio_eq", "SSZ.V26.Freq.gammaRec", "SSZ.V26.Freq.dRec",
        "SSZ.V26.Freq.RecipDoppler.hf0", "SSZ.V26.Freq.RecipDoppler.hfPlus",
        "SSZ.V26.Freq.RecipDoppler.hprod", "SSZ.V26.Freq.sqrt_fPlus_fMinus",
        "SSZ.V26.Freq.betaRec_lt_one", "SSZ.V26.Freq.neg_one_lt_betaRec",
        "SSZ.V26.Freq.betaRec_mem_Icc", "SSZ.V26.Freq.artanh_betaRec"} & pd)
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
    check("probe target first", "ratio_eq" in axiom_lines[0])
    check("probe no sorryAx", "sorryAx" not in probe)
    check("compile log ENDE 0", (ROOT / EV / "run1/compile.log").read_text().rstrip().endswith("ENDE 0"))
    controls_dir = ROOT / EV / "negative-controls"
    nc1 = json.loads((controls_dir / "run1/reproduction.json").read_text())
    nc2 = json.loads((controls_dir / "run2/reproduction.json").read_text())
    nc_inputs = json.loads((controls_dir / "reproduction-inputs.json").read_text())
    check("negative controls actual Lean compile exit zero", nc1["ok"] is True
          and nc1["exitCodes"] == {"directDependencyCompile": 0, "targetCompile": 0,
                                   "negativeControlsCompile": 0})
    check("negative controls seventeen actual examples", nc1["axiomProbe"]["coveredCount"] == 17
          and len(nc1["examples"]) == 17 and set(nc_inputs["controls"]["expectedExamples"]) == set(nc1["examples"]))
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
    failed_control_log = controls_dir / "failed-run1-nat-inference/compile.log"
    check("negative controls Nat-inference failed attempt preserved", failed_control_log.is_file()
          and "unsolved goals" in failed_control_log.read_text()
          and nc_inputs.get("revision") == 2 and nc_inputs.get("correction", {}).get("previousControlsSha256"))
    history = json.loads((ROOT / EV / "history-verification.json").read_text())
    check("history three revisions byte-identical", history["allByteIdentical"] is True
          and len(history["results"]) == 3
          and all(item["byteIdenticalToE033990"] for item in history["results"]))
    check("history block hash", all(item["blockSha256"] == BLOCK_SHA
          and item["blockBytes"] == 459 for item in history["results"]))
    snapshot_ok = len(history.get("snapshots", [])) == 3
    for snapshot in history.get("snapshots", []):
        raw = (ROOT / snapshot["path"]).read_bytes()
        block = b"".join(raw.splitlines(keepends=True)[128:140])
        snapshot_ok = snapshot_ok and sha(ROOT / snapshot["path"]) == snapshot["sha256"] \
            and len(raw) == snapshot["bytes"] \
            and hashlib.sha256(block).hexdigest() == snapshot["blockSha256"] == BLOCK_SHA \
            and len(block) == 459
    check("history snapshots hash and block verified", snapshot_ok)
    source_path = ROOT.parent / "beweise-repo" / SOURCE_REL
    source = source_path.read_text()
    check("source hash and target lines", sha(source_path) == SOURCE_SHA
          and source.splitlines()[128:140] == [
              "theorem ratio_eq : (1 + betaRec R) / (1 - betaRec R) = R.fPlus / R.fMinus := by",
              "  have hsum : 0 < R.fPlus + R.fMinus := fSum_pos R",
              "  have hnum : 1 + betaRec R = 2 * R.fPlus / (R.fPlus + R.fMinus) := by",
              "    unfold betaRec",
              "    field_simp [ne_of_gt hsum]",
              "    ring",
              "  have hden : 1 - betaRec R = 2 * R.fMinus / (R.fPlus + R.fMinus) := by",
              "    unfold betaRec",
              "    field_simp [ne_of_gt hsum]",
              "    ring",
              "  rw [hnum, hden]",
              "  field_simp [ne_of_gt R.hfMinus, ne_of_gt hsum]"])
    page_text = (ROOT / PAGE_REL).read_text()
    blocks = re.findall(r"<details><summary>Gesamte Quelle anzeigen</summary><pre>(.*?)</pre></details>",
                        page_text, re.S)
    check("embedded full source byte-exact", len(blocks) == 1 and html.unescape(blocks[0]) == source)

    # ---------- curation record and queue state ----------
    curation = json.loads((ROOT / CURATION_REL).read_text())
    check("curation id/fullName", curation["id"] == UNIT
          and curation["fullName"] == "SSZ.V26.Freq.ratio_eq")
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
                f"{EV}/history/HEAD.DynamicReciprocalFrequencyReconstruction.lean",
                f"{EV}/run1/compile.log", f"{EV}/run1/axiom-probe.log",
                f"{EV}/run1/kernel-export.raw.log", f"{EV}/run1/reproduction.json",
                f"{EV}/run1/target.jsonl", f"{EV}/run2/reproduction.json",
                f"{EV}/reproduction-inputs.json",
                f"{EV}/negative-controls/NegativeControls.lean",
                f"{EV}/negative-controls/reproduction-inputs.json",
                f"{EV}/negative-controls/run1/compile.log",
                f"{EV}/negative-controls/run1/reproduction.json",
                f"{EV}/negative-controls/run2/reproduction.json",
                f"{EV}/negative-controls/failed-run1-nat-inference/compile.log",
                "scripts/reproduce_v26_freq_ratio_eq_unit.py",
                "scripts/reproduce_v26_freq_ratio_eq_negative_controls.py",
                "scripts/build_v26_freq_ratio_eq_page.py",
                "scripts/qa_v26_freq_ratio_eq_page.py",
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
        check("title theorem id", "ratio_eq" in page.title())
        check("header theorem detail", page.locator("#theorem-detail h1 code").inner_text() == "SSZ.V26.Freq.ratio_eq")
        check("source sha visible", SOURCE_SHA in page.inner_text("#theorem-detail"))
        check("elaborated type present", "instHDiv.hDiv" in page.inner_text("main"))
        check("five honest player steps", page.locator(".proof-player article.step").count() == 5)
        check("full source details present", page.locator("text=Gesamte Quelle anzeigen").count() == 1)
        check("typeDeps/proofDeps details present", page.locator("text=typeDeps").count() >= 1 and page.locator("text=proofDeps").count() >= 1)
        check("beta sister page crosslinks present", page.locator("a[href='ssz-v26-freq-betarec-lt-one.html']").count() >= 1
              and page.locator("a[href='ssz-v26-freq-neg-one-lt-betarec.html']").count() >= 1
              and page.locator("a[href='ssz-v26-freq-betarec-mem-ioo.html']").count() >= 1)
        check("counterexamples and totalization distinction present", "Totalisierung" in page.inner_text("main")
              and "f₊=2, f₋=0" in page.inner_text("main") and "field_simp" in page.inner_text("main"))
        check("open beta endpoints and zero marker present", page.locator("#beta-minus-open").count() == 1
              and page.locator("#beta-plus-open").count() == 1 and page.locator("#zero-bound").count() == 1)
        def calc(): return page.inner_text("#calc")
        page.click('[data-preset="2"]')
        text = calc()
        check("viz u=4 beta from frequencies", "β(Frequenzen)=(f₊−f₋)/S=0.600000000" in text, text)
        check("viz u=4 beta from u", "β(u)=(u−1)/(u+1)=0.6" in text)
        check("viz u=4 positive summands", "1+β=1.600000000 > 0: true" in text
              and "1−β=0.400000000 > 0: true" in text)
        check("viz u=4 ratio from frequencies and direct", "(1+β)/(1−β)(Frequenzen)=4.000000000" in text
              and "f₊/f₋(direkt)=4.000000000" in text)
        check("viz u=4 exact values", "exakt: β=3/5, 1+β=8/5, 1−β=2/5, ratio=4" in text, text)
        check("viz u=4 numeric equality and nonzero endpoint", "Gleichheit numerisch: true" in text
              and "Endpunkt ratio=0 erreicht: false" in text)
        numerator_width = float(page.get_attribute("#numerator-bar", "width"))
        denominator_width = float(page.get_attribute("#denominator-bar", "width"))
        check("viz positive bars with numerator greater than denominator", numerator_width > denominator_width > 0,
              (numerator_width, denominator_width))
        bx = float(page.get_attribute("#beta-point", "cx"))
        check("viz beta point inside open interval", abs(bx - 422) < 1e-6
              and float(page.get_attribute("#beta-minus-open", "cx")) == 70
              and float(page.get_attribute("#beta-plus-open", "cx")) == 510, bx)
        cx = float(page.get_attribute("#ratio-point", "cx"))
        check("viz ratio point and positive distance", abs(cx - 422) < 1e-6
              and page.get_attribute("#positive-distance-line", "x1") == "70"
              and float(page.get_attribute("#positive-distance-line", "x2")) == cx, cx)
        page.click('[data-preset="1"]')
        check("viz u=2 exact thirds", "exakt: β=1/3, 1+β=4/3, 1−β=2/3, ratio=2" in calc(), calc())
        page.click('[data-preset="0"]');check("viz u=1 exact", "exakt: β=0, 1+β=1, 1−β=1, ratio=1" in calc(), calc())
        page.click('[data-preset="-2"]');check("viz u=1/4 exact", "exakt: β=-3/5, 1+β=2/5, 1−β=8/5, ratio=1/4" in calc(), calc())
        page.click('[data-preset="4"]');check("viz u=16 exact", "exakt: β=15/17, 1+β=32/17, 1−β=2/17, ratio=16" in calc(), calc())
        page.click('[data-preset="-4"]');check("viz u=1/16 exact", "exakt: β=-15/17, 1+β=2/17, 1−β=32/17, ratio=1/16" in calc(), calc())
        page.click('[data-preset="8"]');check("viz u=256 exact", "exakt: β=255/257, 1+β=512/257, 1−β=2/257, ratio=256" in calc(), calc())
        page.click('[data-preset="-8"]');check("viz u=1/256 exact", "exakt: β=-255/257, 1+β=2/257, 1−β=512/257, ratio=1/256" in calc(), calc())
        page.click('[data-preset="2"]');page.locator("#f0").fill("6");page.locator("#f0").dispatch_event("input")
        text = calc()
        check("viz f0 slider changes frequencies but not beta", "f₀=6.00 Hz" in text
              and "f₊=12.000000000" in text and "f₋=3.000000000" in text
              and "β(Frequenzen)=(f₊−f₋)/S=0.600000000" in text, text)
        check("viz f0=6 keeps exact ratio", "(1+β)/(1−β)(Frequenzen)=4.000000000" in text
              and "exakt: β=3/5, 1+β=8/5, 1−β=2/5, ratio=4" in text)
        page.locator("#f0").fill("6.5");page.locator("#f0").dispatch_event("input")
        check("viz noninteger scale keeps valid exact ratio", "(1+β)/(1−β)(Frequenzen)=4.000000000" in calc()
              and "exakt: β=3/5, 1+β=8/5, 1−β=2/5, ratio=4" in calc(), calc())
        page.click('[data-preset="0"]')
        check("viz preset resets f0 and logu", "f₀=10.00 Hz" in calc()
              and "exakt: β=0, 1+β=1, 1−β=1, ratio=1" in calc())
        check("player initial count", page.inner_text("#step-count") == "Schritt 1/5")
        check("player step1 formula sync", page.inner_text("#step-formula").startswith("Schritt 1"))
        page.click("#next");check("player next", page.inner_text("#step-count") == "Schritt 2/5")
        check("player step2 formula sync", page.inner_text("#step-formula").startswith("Schritt 2"))
        check("player step2 visible", page.locator(".step.active h3").inner_text().startswith("2."))
        page.click("#next");page.click("#next");page.click("#next")
        check("player step5", page.inner_text("#step-count") == "Schritt 5/5")
        check("player step5 formula sync", page.inner_text("#step-formula").startswith("Schritt 5"))
        page.click("#next");check("player next clamped at 5", page.inner_text("#step-count") == "Schritt 5/5")
        page.click("#prev");check("player prev", page.inner_text("#step-count") == "Schritt 4/5")
        page.locator("#step-slider").fill("0");page.locator("#step-slider").dispatch_event("input")
        check("player slider reset", page.inner_text("#step-count") == "Schritt 1/5")
        page.click("#play");check("player play toggles pause label", "Pause" in page.inner_text("#play"))
        page.click("#play");check("player pause toggles back", "Automatisch" in page.inner_text("#play"))
        page.click("#reset");check("player reset button", page.inner_text("#step-count") == "Schritt 1/5")
        page.screenshot(path=str(out / "desktop.png"), full_page=True);report["screenshots"].append("desktop.png")
        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        mobile.on("console", lambda m: report["consoleErrors"].append(m.text) if m.type == "error" else None)
        mobile.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        mobile.on("response", lambda r: report["responseErrors"].append(f"{r.status} {r.url}") if r.status >= 400 else None)
        mobile.goto(f"{base}/{PAGE_REL}", wait_until="networkidle");mobile.click('[data-preset="-8"]')
        check("mobile viz works", "exakt: β=-255/257, 1+β=2/257, 1−β=512/257, ratio=1/256" in mobile.inner_text("#calc"))
        overflow = mobile.evaluate("document.documentElement.scrollWidth - document.documentElement.clientWidth")
        check("mobile no horizontal overflow", overflow <= 1, overflow)
        mobile.click("#next");check("mobile player works", mobile.inner_text("#step-count") == "Schritt 2/5")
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
