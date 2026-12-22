#!/usr/bin/env python3
"""QA for betarec_mem_Icc-372d6da640 and its Ioo/Icc proof page.

Usage: python3 scripts/qa_v26_freq_betarec_mem_icc_page.py BASE_URL OUT_DIR [local|pre|post]

local expects pending review/curation and an incomplete queue item; pre expects
verified review, publicEvidence=null and queue 13/14; post expects registered
publicEvidence and a complete 14/14 item. Mathematical expectations are computed
independently with exact rational arithmetic and actual Lean control artifacts.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import html
import json
import os
from pathlib import Path
import re
import sys
import urllib.request

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
UNIT = "betarec_mem_icc-372d6da640"
PAGE_REL = "proofs/ssz-v26-freq-betarec-mem-icc.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/v26-freq-betarec-mem-icc.md"
GOLD_REL = "data/proof-atlas/review/v26-freq-betarec-mem-icc-principles.csv"
EV = "data/proof-atlas/evidence/v26_freq_betarec_mem_icc_b64ceaa0_0bf3722"
PIN_REL = "data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_mem_icc.jsonl"
SOURCE_SHA = "b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82"
SOURCE_REL = "forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean"
RECEIPT_SHA = "2b696e912330546af5cc720ebf64646ca5da24b454bf620357e67343e47463f6"
HISTORY_SHA = "4678deb2a20e71eb0354da39f97fdba923e829530ab1e84705a50f123b4bc2fe"
BLOCK_SHA = "c8adc845ea9f5e26b7b4db196619478f4ae6ead8b93d08e62ef29a78f30489e2"
CONTROLS_SHA = "4cfaaffc0bfb20c202497389a67972dbbc48a0fd2105123506c48a1a817d7e9a"
TARGET_BLOCK = [
    "theorem betaRec_mem_Icc : betaRec R ∈ Set.Icc (-1 : ℝ) 1 :=",
    "  Set.Ioo_subset_Icc_self (betaRec_mem_Ioo R)",
]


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
    def beta(u: Fraction) -> Fraction:
        return (u - 1) / (u + 1)

    expected = {
        Fraction(1): (Fraction(0), Fraction(1), Fraction(1)),
        Fraction(2): (Fraction(1, 3), Fraction(4, 3), Fraction(2, 3)),
        Fraction(4): (Fraction(3, 5), Fraction(8, 5), Fraction(2, 5)),
        Fraction(1, 4): (Fraction(-3, 5), Fraction(2, 5), Fraction(8, 5)),
        Fraction(16): (Fraction(15, 17), Fraction(32, 17), Fraction(2, 17)),
        Fraction(1, 16): (Fraction(-15, 17), Fraction(2, 17), Fraction(32, 17)),
        Fraction(256): (Fraction(255, 257), Fraction(512, 257), Fraction(2, 257)),
        Fraction(1, 256): (Fraction(-255, 257), Fraction(2, 257), Fraction(512, 257)),
    }
    for u, (want, lower, upper) in expected.items():
        got = beta(u)
        check(f"math exact beta u={u}", got == want, got)
        check(f"math exact distances u={u}", got + 1 == lower and 1 - got == upper,
              (got + 1, 1 - got))
        check(f"math strict Ioo u={u}", -1 < got < 1, got)
        check(f"math closed Icc u={u}", -1 <= got <= 1, got)
        check(f"math reciprocal sign u={u}", beta(1 / u) == -got, beta(1 / u))
    for u in (Fraction(1, 1000000), Fraction(1, 16), Fraction(37, 10), Fraction(16), Fraction(1000000)):
        got = beta(u)
        check(f"math strict bounds additional u={u}", -1 < got < 1, got)
        check(f"math closed bounds additional u={u}", -1 <= got <= 1, got)
        check(f"math positive distances additional u={u}", got + 1 > 0 and 1 - got > 0,
              (got + 1, 1 - got))
    check("math upper limit approached not reached", beta(Fraction(1000000)) < 1
          and abs(float(beta(Fraction(1000000))) - 1) < 0.00001, beta(Fraction(1000000)))
    check("math lower limit approached not reached", beta(Fraction(1, 1000000)) > -1
          and abs(float(beta(Fraction(1, 1000000))) + 1) < 0.00001, beta(Fraction(1, 1000000)))

    def beta_frequencies(f0: Fraction) -> Fraction:
        fp, fm = 2 * f0, f0 / 2
        return (fp - fm) / (fp + fm)
    check("math beta independent of f0", beta_frequencies(Fraction(3))
          == beta_frequencies(Fraction(17)) == Fraction(3, 5))
    for endpoint in (Fraction(-1), Fraction(1)):
        check(f"math endpoint {endpoint} belongs to Icc", -1 <= endpoint <= 1)
        check(f"math endpoint {endpoint} excluded from Ioo", not (-1 < endpoint < 1))
    for value in (Fraction(-3), Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3)):
        in_ioo = -1 < value < 1
        in_icc = -1 <= value <= 1
        check(f"math Ioo subset Icc point {value}", not in_ioo or in_icc, (in_ioo, in_icc))
    check("math counterexample upper beta=3", Fraction(2 - (-1), 2 + (-1)) == 3
          and not (-1 < Fraction(3) < 1) and not (-1 <= Fraction(3) <= 1))
    check("math counterexample lower beta=-3", Fraction(-1 - 2, -1 + 2) == -3
          and not (-1 < Fraction(-3) < 1) and not (-1 <= Fraction(-3) <= 1))
    lean_zero = Fraction(0)  # Lean totalizes (1-(-1))/(1+(-1)) = 2/0 to zero.
    check("math totalized zero value", lean_zero == 0)
    check("math totalized degenerate Ioo membership", -1 < lean_zero < 1)
    check("math totalized degenerate Icc membership", -1 <= lean_zero <= 1)

    # ---------- local artifact pins ----------
    pin_records = [json.loads(line) for line in (ROOT / PIN_REL).read_text().splitlines()
                   if line.startswith("{")]
    check("pin single record", len(pin_records) == 1)
    rec = pin_records[0]
    check("pin name", rec["name"] == "SSZ.V26.Freq.betaRec_mem_Icc")
    check("pin axioms whitelist", rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"])
    check("pin exact elaborated type", rec["elaboratedType"] ==
          "∀ (R : SSZ.V26.Freq.RecipDoppler), Set.instMembership.mem (Set.Icc (-1) 1) (SSZ.V26.Freq.betaRec R)",
          rec["elaboratedType"])
    check("pin typeDeps/proofDeps counts", len(rec["typeDeps"]) == 13 and len(rec["proofDeps"]) == 11,
          (len(rec["typeDeps"]), len(rec["proofDeps"])))
    pd = set(rec["proofDeps"])
    check("pin direct component proofDeps", {"Set.Ioo_subset_Icc_self",
          "SSZ.V26.Freq.betaRec_mem_Ioo", "SSZ.V26.Freq.betaRec"} <= pd)
    check("pin honest non-direct dependencies", not {
        "SSZ.V26.Freq.betaRec_mem_Icc", "SSZ.V26.Freq.neg_one_lt_betaRec",
        "SSZ.V26.Freq.betaRec_lt_one", "SSZ.V26.Freq.ratio_eq", "SSZ.V26.Freq.artanh_betaRec",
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
    # F2: hash and count the complete versioned raw logs, not only run1 versus run2.
    inputs = json.loads((ROOT / EV / "reproduction-inputs.json").read_text())
    receipt = json.loads((ROOT / EV / "receipt.json").read_text())
    reports = {"run1": r1, "run2": r2}
    raw_logs = {}
    for run in ("run1", "run2"):
        raw_path = ROOT / EV / run / "kernel-export.raw.log"
        raw = raw_path.read_bytes()
        lines = raw.decode("utf-8").splitlines()
        records = [json.loads(line) for line in lines[1:-1]]
        raw_logs[run] = (raw_path, raw, lines, records)
    check("raw kernel logs framing and 162 records",
          all(lines[0] == "KERNEL_EXPORT_BEGIN" and lines[-1] == "KERNEL_EXPORT_END 162"
              and len(lines) == 164 and len(records) == 162
              for _, _, lines, records in raw_logs.values()))
    check("raw kernel log hashes match both reports and receipt",
          all(hashlib.sha256(raw).hexdigest() == reports[run]["artifactSha256"]["kernelExportLog"]
              == receipt["kernelExport"]["rawLogSha256"]
              for run, (_, raw, _, _) in raw_logs.items()))
    check("raw kernel log record counts match reports receipt and END",
          all(reports[run]["recordCount"] == len(records)
              == receipt["kernelExport"]["recordCount"] == 162
              and lines[-1] == f"KERNEL_EXPORT_END {len(records)}"
              for run, (_, _, lines, records) in raw_logs.items()))
    check("raw kernel target records equal pin",
          all(len([record for record in records
                   if record.get("name") == "SSZ.V26.Freq.betaRec_mem_Icc"]) == 1
              and [record for record in records
                   if record.get("name") == "SSZ.V26.Freq.betaRec_mem_Icc"][0] == rec
              for _, _, _, records in raw_logs.values()))
    basis = inputs["fixedExpectationBasis"]
    check("fixed expectation basis full hash matches raw export",
          sha(ROOT / basis["path"]) == basis["sha256"]
          == hashlib.sha256(raw_logs["run1"][1]).hexdigest()
          == hashlib.sha256(raw_logs["run2"][1]).hexdigest())
    check("olean hashes identical across runs",
          r1["artifactSha256"]["targetOlean"] == r2["artifactSha256"]["targetOlean"]
          and r1["artifactSha256"]["dependencyOlean"] == r2["artifactSha256"]["dependencyOlean"])
    probe = (ROOT / EV / "run1/axiom-probe.log").read_text()
    axiom_lines = [line for line in probe.splitlines() if "depends on axioms" in line]
    check("probe covers 41 theorems", len(axiom_lines) == 41, len(axiom_lines))
    check("probe target first", "betaRec_mem_Icc" in axiom_lines[0])
    check("probe no sorryAx", "sorryAx" not in probe)
    check("compile log ENDE 0", (ROOT / EV / "run1/compile.log").read_text().rstrip().endswith("ENDE 0"))

    controls_dir = ROOT / EV / "negative-controls"
    nc1 = json.loads((controls_dir / "run1/reproduction.json").read_text())
    nc2 = json.loads((controls_dir / "run2/reproduction.json").read_text())
    nc_inputs = json.loads((controls_dir / "reproduction-inputs.json").read_text())
    check("negative controls compile exit zero", nc1["ok"] is True and nc2["ok"] is True
          and nc1["exitCodes"] == nc2["exitCodes"] == {"directDependencyCompile": 0,
          "targetCompile": 0, "negativeControlsCompile": 0})
    check("negative controls 22 actual examples", nc1["axiomProbe"]["coveredCount"] == 22
          and len(nc1["examples"]) == 22
          and set(nc_inputs["controls"]["expectedExamples"]) == set(nc1["examples"]))
    check("negative controls no sorryAx and whitelist", nc1["noSorryAx"] is True
          and nc1["axiomProbe"]["noSorryAx"] is True
          and set(nc1["axiomProbe"]["allowedAxioms"]) == {"Classical.choice", "Quot.sound", "propext"}
          and "sorryAx" not in (controls_dir / "run1/compile.log").read_text())
    check("negative controls fixed source hash", sha(ROOT / nc_inputs["controls"]["path"])
          == nc_inputs["controls"]["sha256"] == nc1["controlsSha256"])
    check("negative controls runs byte-identical",
          all((controls_dir / "run1" / rel).read_bytes() == (controls_dir / "run2" / rel).read_bytes()
              for rel in ("compile.log", "reproduction.json"))
          and nc1["artifactSha256"]["controlsOlean"] == nc2["artifactSha256"]["controlsOlean"])
    controls_source = (controls_dir / "NegativeControls.lean").read_text()
    check("negative controls independent of target theorems",
          "betaRec_mem_Icc" not in controls_source and "betaRec_mem_Ioo" not in controls_source)
    check("negative controls report hash", sha(controls_dir / "run1/reproduction.json") == CONTROLS_SHA)

    history = json.loads((ROOT / EV / "history-verification.json").read_text())
    check("history three target blocks byte-identical", history["allTargetBlocksByteIdentical"] is True
          and len(history["results"]) == 3
          and all(item["targetBlockByteIdenticalToE033990"] is True for item in history["results"]))
    check("history whole-file equality explicitly scoped", history["allSourceFilesByteIdentical"] is False
          and [item["sourceFileByteIdenticalToE033990"] for item in history["results"]] == [True, False, False]
          and history["results"][0]["sourceSha256"] != history["results"][1]["sourceSha256"]
          and history["results"][1]["sourceSha256"] == history["results"][2]["sourceSha256"] == SOURCE_SHA)
    check("history block hash and bytes", all(item["blockSha256"] == BLOCK_SHA
          and item["blockBytes"] == 110 for item in history["results"]))
    snapshot_ok = len(history.get("snapshots", [])) == 3
    for snapshot in history.get("snapshots", []):
        raw = (ROOT / snapshot["path"]).read_bytes()
        block = b"".join(raw.splitlines(keepends=True)[75:77])
        snapshot_ok = snapshot_ok and sha(ROOT / snapshot["path"]) == snapshot["sha256"] \
            and len(raw) == snapshot["bytes"] \
            and hashlib.sha256(block).hexdigest() == snapshot["blockSha256"] == BLOCK_SHA \
            and len(block) == 110
    check("history snapshots hash and block verified", snapshot_ok)
    check("receipt hash", sha(ROOT / EV / "receipt.json") == RECEIPT_SHA)
    check("history report hash", sha(ROOT / EV / "history-verification.json") == HISTORY_SHA)
    source_path = ROOT.parent / "beweise-repo" / SOURCE_REL
    source = source_path.read_text()
    check("source hash and target lines", sha(source_path) == SOURCE_SHA
          and source.splitlines()[75:77] == TARGET_BLOCK)
    page_text = (ROOT / PAGE_REL).read_text()
    blocks = re.findall(r"<details><summary>Gesamte Quelle anzeigen</summary><pre>(.*?)</pre></details>",
                        page_text, re.S)
    check("embedded full source byte-exact", len(blocks) == 1 and html.unescape(blocks[0]) == source)

    # ---------- curation record and queue state ----------
    curation = json.loads((ROOT / CURATION_REL).read_text())
    check("curation id/fullName", curation["id"] == UNIT
          and curation["fullName"] == "SSZ.V26.Freq.betaRec_mem_Icc")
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
    artifact_rels = (
        PAGE_REL, PIN_REL, CURATION_REL, REVIEW_REL, GOLD_REL,
        f"{EV}/receipt.json", f"{EV}/history-verification.json", f"{EV}/history/README.md",
        f"{EV}/history/e033990.DynamicReciprocalFrequencyReconstruction.lean",
        f"{EV}/history/2dc7467.DynamicReciprocalFrequencyReconstruction.lean",
        f"{EV}/history/HEAD.DynamicReciprocalFrequencyReconstruction.lean",
        f"{EV}/run1/compile.log", f"{EV}/run1/axiom-probe.log",
        f"{EV}/run1/kernel-export.raw.log", f"{EV}/run1/reproduction.json",
        f"{EV}/run1/target.jsonl", f"{EV}/run2/reproduction.json", f"{EV}/reproduction-inputs.json",
        f"{EV}/negative-controls/NegativeControls.lean", f"{EV}/negative-controls/reproduction-inputs.json",
        f"{EV}/negative-controls/run1/compile.log", f"{EV}/negative-controls/run1/reproduction.json",
        f"{EV}/negative-controls/run2/reproduction.json",
        "scripts/reproduce_v26_freq_betarec_mem_icc_unit.py",
        "scripts/reproduce_v26_freq_betarec_mem_icc_negative_controls.py",
        "scripts/build_v26_freq_betarec_mem_icc_page.py",
        "scripts/qa_v26_freq_betarec_mem_icc_page.py",
        "data/proof-atlas/curation-index.json", "data/proof-atlas/work-queue.json",
    )
    for rel in artifact_rels:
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
        browser = p.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
                                    headless=True, args=["--no-sandbox"])
        page = browser.new_page(viewport={"width": 1280, "height": 900})
        page.on("console", lambda m: report["consoleErrors"].append(m.text) if m.type == "error" else None)
        page.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        page.on("response", lambda r: report["responseErrors"].append(f"{r.status} {r.url}")
                if r.status >= 400 else None)
        page.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        check("title theorem id", "betaRec_mem_Icc" in page.title())
        check("header theorem detail", page.locator("#theorem-detail h1 code").inner_text()
              == "SSZ.V26.Freq.betaRec_mem_Icc")
        check("source sha visible", SOURCE_SHA in page.inner_text("#theorem-detail"))
        check("elaborated type present", "Set.Icc" in page.inner_text("main"))
        check("three honest player steps", page.locator(".proof-player article.step").count() == 3)
        check("full source details present", page.locator("text=Gesamte Quelle anzeigen").count() == 1)
        check("typeDeps/proofDeps details present", page.locator("text=typeDeps").count() >= 1
              and page.locator("text=proofDeps").count() >= 1)
        check("sister page crosslinks present",
              page.locator("a[href='ssz-v26-freq-betarec-mem-ioo.html']").count() >= 1
              and page.locator("a[href='ssz-v26-freq-ratio-eq.html']").count() >= 1)
        check("counterexamples and totalization distinction present",
              "Gegenbeispiele" in page.inner_text("main")
              and "Hypothesenunabhängigkeit" in page.inner_text("main")
              and "Totaldivision" in page.inner_text("main"))
        check("Ioo open endpoint markers", page.locator("#ioo-lower-open").count() == 1
              and page.locator("#ioo-upper-open").count() == 1
              and page.get_attribute("#ioo-lower-open", "cx") == "70"
              and page.get_attribute("#ioo-upper-open", "cx") == "510"
              and page.get_attribute("#ioo-lower-open", "fill") == "#111827")
        check("Icc closed endpoint markers", page.locator("#icc-lower-closed").count() == 1
              and page.locator("#icc-upper-closed").count() == 1
              and page.get_attribute("#icc-lower-closed", "cx") == "70"
              and page.get_attribute("#icc-upper-closed", "cx") == "510"
              and page.get_attribute("#icc-lower-closed", "fill") == "#ffcc66")

        def calc():
            return page.inner_text("#calc")

        preset_by_u = {Fraction(1): "0", Fraction(2): "1", Fraction(4): "2", Fraction(1, 4): "-2",
                       Fraction(16): "4", Fraction(1, 16): "-4", Fraction(256): "8", Fraction(1, 256): "-8"}
        exact_line = {
            Fraction(1): "exakt: β=0, β+1=1, 1−β=1, Ioo=true, Icc=true",
            Fraction(2): "exakt: β=1/3, β+1=4/3, 1−β=2/3, Ioo=true, Icc=true",
            Fraction(4): "exakt: β=3/5, β+1=8/5, 1−β=2/5, Ioo=true, Icc=true",
            Fraction(1, 4): "exakt: β=-3/5, β+1=2/5, 1−β=8/5, Ioo=true, Icc=true",
            Fraction(16): "exakt: β=15/17, β+1=32/17, 1−β=2/17, Ioo=true, Icc=true",
            Fraction(1, 16): "exakt: β=-15/17, β+1=2/17, 1−β=32/17, Ioo=true, Icc=true",
            Fraction(256): "exakt: β=255/257, β+1=512/257, 1−β=2/257, Ioo=true, Icc=true",
            Fraction(1, 256): "exakt: β=-255/257, β+1=2/257, 1−β=512/257, Ioo=true, Icc=true",
        }
        for u, (want, _, _) in expected.items():
            page.click(f'[data-preset="{preset_by_u[u]}"]')
            text = calc()
            check(f"viz exact preset u={u}", exact_line[u] in text, text)
            check(f"viz both memberships u={u}", "Ioo (−1,1): true,  Icc [−1,1]: true" in text
                  and "Ioo⊆Icc angewendet: true" in text, text)
            check(f"viz finite endpoint not reached u={u}", "endlicher Preset erreicht Endpunkt: false" in text)
            want_x = 70 + 440 * (float(want) + 1) / 2
            x_ioo = float(page.get_attribute("#ioo-beta-point", "cx"))
            x_icc = float(page.get_attribute("#icc-beta-point", "cx"))
            check(f"viz synchronized points u={u}", abs(x_ioo - want_x) < 1e-6
                  and abs(x_icc - want_x) < 1e-6, (x_ioo, x_icc, want_x))
        page.click('[data-preset="2"]')
        text = calc()
        check("viz u=4 frequencies and delta", "f₊=20.000000000" in text
              and "f₋=5.000000000" in text and "Differenz=0.000e+0" in text, text)
        page.locator("#f0").fill("6")
        page.locator("#f0").dispatch_event("input")
        text = calc()
        check("viz f0 slider changes frequencies", "f₀=6.00 Hz" in text
              and "f₊=12.000000000" in text and "f₋=3.000000000" in text, text)
        check("viz f0 slider preserves beta", "β(Frequenzen)=(f₊−f₋)/S=0.600000000" in text
              and "Differenz=0.000e+0" in text, text)
        page.locator("#f0").fill("6.5")
        page.locator("#f0").dispatch_event("input")
        check("viz noninteger scale preserves exact beta", "exakt: β=3/5" in calc())
        page.click('[data-preset="0"]')
        check("viz preset resets f0", "f₀=10.00 Hz" in calc() and "exakt: β=0" in calc())

        for endpoint, expected_x in ((-1, 70), (1, 510)):
            page.click(f'[data-endpoint="{endpoint}"]')
            text = calc()
            check(f"viz manual endpoint {endpoint} Ioo false Icc true",
                  "Ioo (−1,1): false" in text and "Icc [−1,1]: true" in text
                  and "Ioo=false und Icc=true" in text, text)
            check(f"viz manual endpoint {endpoint} not finite-u reachable",
                  "endliches positives u erzeugt diesen Endpunkt: false" in text)
            check(f"viz manual endpoint {endpoint} point position",
                  float(page.get_attribute("#ioo-beta-point", "cx")) == expected_x
                  and float(page.get_attribute("#icc-beta-point", "cx")) == expected_x)
        for kind, label in (("upper", "Gegenbeispiel f₊=2, f₋=−1"), ("lower", "Gegenbeispiel f₊=−1, f₋=2")):
            page.click(f'[data-counterexample="{kind}"]')
            text = calc()
            check(f"viz counterexample {kind} outside both", label in text
                  and "Ioo (−1,1): false" in text and "Icc [−1,1]: false" in text
                  and "außerhalb beider Intervalle: true" in text, text)
            check(f"viz counterexample {kind} not structure", "keine RecipDoppler-Instanz: true" in text)
        page.click('[data-counterexample="zero"]')
        text = calc()
        check("viz totalized zero memberships", "Lean totalisiert 2/0=0" in text
              and "Ioo (−1,1): true" in text and "Icc [−1,1]: true" in text, text)
        check("viz totalized zero not hypothesis independence",
              "degenerativ Ioo=true und Icc=true, aber keine RecipDoppler-Instanz" in text
              and "allgemeine Hypothesenunabhängigkeit bewiesen: false" in text, text)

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
        mobile.on("console", lambda m: report["consoleErrors"].append(m.text) if m.type == "error" else None)
        mobile.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        mobile.on("response", lambda r: report["responseErrors"].append(f"{r.status} {r.url}")
                  if r.status >= 400 else None)
        mobile.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        mobile.click('[data-preset="-8"]')
        check("mobile exact preset works", exact_line[Fraction(1, 256)] in mobile.inner_text("#calc"))
        overflow = mobile.evaluate("document.documentElement.scrollWidth - document.documentElement.clientWidth")
        check("mobile no horizontal overflow", overflow <= 1, overflow)
        mobile.click("#next")
        check("mobile player works", mobile.inner_text("#step-count") == "Schritt 2/3")
        mobile.click('[data-endpoint="1"]')
        check("mobile endpoint semantics work", "Ioo (−1,1): false" in mobile.inner_text("#calc")
              and "Icc [−1,1]: true" in mobile.inner_text("#calc"))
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
