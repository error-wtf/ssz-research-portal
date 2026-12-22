#!/usr/bin/env python3
"""QA for sister unit a4-2fa23dbcce and its unchanged shared A4 page.

Usage: python3 scripts/qa_totderiv_a4_eigen_ssz_page.py BASE_URL OUT_DIR

The complete 179-check mathematical/browser QA of the shared page is executed
as a subprocess.  This wrapper adds sister-specific source, schema-2, transfer,
queue, interaction and public-record checks.  During the two-commit evidence
rollout a public record may still have publicEvidence=null; final acceptance
separately asserts the registered evidence and complete public queue item.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import urllib.request

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parent / "beweise-repo"
UNIT = "a4-2fa23dbcce"
SHARED = "a4-2ec5c2e4eb"
SOURCE = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
PROJECT = "projekte/mathverify/Mathverify/E067B2A3Derivative.lean"
FULL_HASH = "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a"
PAGE_REL = "proofs/totderiv-a4.html"
PAGE_SHA = "5ac8084a386289e18e8559b94eacafe4849674d186fd7e6ae02feb89a107fa87"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/totderiv-a4-eigen-ssz.md"
REVIEW_SHA = "f58c1cae2d102447cd0d7313a41d1a6fbcf904fe348ba3654959ffd1a1b14b39"
GOLD_REL = "data/proof-atlas/review/totderiv-a4-eigen-ssz-principles.csv"
GOLD_SHA = "cf37ab8ff0c4d7f3e2a58e45158ae349633fda4f09d0c87037c41de7e8567db3"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    public = base.startswith("https://")
    report = {"unit": UNIT, "base": base, "pageSha256": PAGE_SHA, "sourceSha256": FULL_HASH,
              "checks": [], "consoleErrors": [], "pageErrors": [], "responseErrors": [],
              "screenshots": [], "ok": False}

    def check(name, condition, detail=""):
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)[:400]})
        if not condition:
            report["failure"] = name
        print(("PASS " if condition else "FAIL ") + name + ("" if condition else f" → {detail}"))

    # Execute the full independent mathematical and interaction suite first.
    shared_dir = out / "shared"
    completed = subprocess.run(
        [sys.executable, str(ROOT / "scripts/qa_totderiv_a4_projekte_page.py"), base, str(shared_dir)],
        text=True, capture_output=True, check=False)
    print(completed.stdout)
    if completed.stderr:
        print(completed.stderr, file=sys.stderr)
    check("shared mathematical QA subprocess exit 0", completed.returncode == 0, completed.returncode)
    shared_report_path = shared_dir / "report.json"
    check("shared QA report exists", shared_report_path.is_file())
    if not shared_report_path.is_file():
        raise RuntimeError("shared QA did not produce a report")
    shared_report = json.loads(shared_report_path.read_text(encoding="utf-8"))
    check("shared mathematical QA 179/179", shared_report.get("ok") is True
          and len(shared_report.get("checks", [])) == 179, len(shared_report.get("checks", [])))
    report["sharedReportSha256"] = sha(shared_report_path)
    report["consoleErrors"].extend(shared_report.get("consoleErrors", []))
    report["pageErrors"].extend(shared_report.get("pageErrors", []))
    report["responseErrors"].extend(shared_report.get("responseErrors", []))

    record = json.loads((ROOT / CURATION_REL).read_text(encoding="utf-8"))
    check("sister record identity and shared link", record.get("id") == UNIT
          and record.get("fullName") == "TotDeriv.a4" and record.get("sharedWith") == SHARED)
    check("sister record source binding", record.get("sourceHash") == "3195a7bce959c8f5"
          and record.get("fullSourceSha256") == FULL_HASH
          and record.get("sourceCommit") == "b5b44c41028742449ac9ce5bdf80b3219718f2b6")
    source = REPO / SOURCE
    project = REPO / PROJECT
    check("fresh byte identity and full hash", source.read_bytes() == project.read_bytes()
          and len(source.read_bytes()) == 6714 and sha(source) == FULL_HASH and sha(project) == FULL_HASH)
    check("eigen/ssz declaration at line 100", source.read_text(encoding="utf-8").splitlines()[99]
          == "noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2")
    check("unchanged shared page hash", sha(ROOT / PAGE_REL) == PAGE_SHA, sha(ROOT / PAGE_REL))
    page_text = (ROOT / PAGE_REL).read_text(encoding="utf-8")
    check("shared page names both items and both paths", UNIT in page_text and SHARED in page_text
          and SOURCE in page_text and PROJECT in page_text)

    check("sister review hash pinned", sha(ROOT / REVIEW_REL) == REVIEW_SHA)
    check("sister gold-set hash pinned", sha(ROOT / GOLD_REL) == GOLD_SHA)
    check("review schema 2 and scoped verdict", record.get("review", {}).get("schemaVersion") == 2
          and record.get("review", {}).get("status") == "verified"
          and record.get("review", {}).get("evidence") == REVIEW_REL
          and bool(record.get("derivationVerifiedScope")))
    sys.path.insert(0, str(ROOT / "scripts"))
    from proof_queue_evidence import integrity_audit_evidence
    integrity = integrity_audit_evidence(ROOT, record)
    check("eight-principle integrity audit passes", integrity.get("ok"), integrity.get("errors"))
    check("product-rule laboratory excluded from verified scope", "Produktregel-Labor" in record["derivationVerifiedScope"]
          and "ausgeschlossen" in record["derivationVerifiedScope"])
    derivation = "\n".join(record.get("derivation", []))
    check("precise sorryAx and helper wording", all(name in derivation for name in (
        "deriv_a3_prule", "deriv_a3closed_explicit", "deriv_forms_consistent",
        "div_two", "div_four", "deriv_scale_q1", "deriv_scale_q2"))
        and "keine dateiweite Exakt-drei-Aussage" in derivation)
    check("no file-wide exactly-three claim in sister record", "genau die drei Theoreme" not in
          json.dumps(record, ensure_ascii=False))

    transfer = record.get("integrityAudit", {}).get("transferBasis", {})
    check("transfer limited to byte identity without fresh eigen run", transfer.get("byteIdentical") is True
          and transfer.get("freshEigenLeanRun") is False and transfer.get("bytes") == 6714
          and transfer.get("sha256") == FULL_HASH)
    receipt = json.loads((ROOT / "data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/receipt.json").read_text())
    check("historical receipt remains attributed to projekte", receipt.get("unit") == SHARED
          and receipt.get("sourceRel") == PROJECT)
    reproduction = json.loads((ROOT / "data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/reproduction/reproduction.json").read_text())
    check("shared reproduction remains attributed and positive", reproduction.get("unit") == SHARED
          and reproduction.get("ok") is True and reproduction.get("recordEqualsPin") is True
          and reproduction.get("noSorryAx") is True
          and reproduction.get("exitCodes") == {"compile": 0, "kernelExport": 0, "axiomProbe": 0})
    pin_lines = (ROOT / "data/proof-atlas/kernel-exports/totderiv_a4.jsonl").read_text().splitlines()
    pin = json.loads(next(line for line in pin_lines if line.startswith("{")))
    check("kernel record has standard axioms and no value-term field", set(pin.get("axioms", []))
          == {"propext", "Classical.choice", "Quot.sound"} and "value" not in pin and "valueTerm" not in pin)

    public_evidence = record.get("publicEvidence")
    if public_evidence is None:
        check("public evidence is pending before live registration", not public)
    else:
        check("registered public evidence matches unchanged page", public_evidence.get("httpStatus") == 200
              and public_evidence.get("contentSha256") == PAGE_SHA
              and public_evidence.get("sourceHash") == "3195a7bce959c8f5"
              and public_evidence.get("sharedWith") == SHARED
              and re.fullmatch(r"[0-9a-f]{40}", public_evidence.get("portalCommit", "")) is not None)

    queue = json.loads((ROOT / "data/proof-atlas/queue-items.json").read_text(encoding="utf-8"))
    item = next(item for item in queue["items"] if item["id"] == UNIT)
    work = json.loads((ROOT / "data/proof-atlas/work-queue.json").read_text(encoding="utf-8"))
    index = json.loads((ROOT / "data/proof-atlas/curation-index.json").read_text(encoding="utf-8"))
    check("curation index contains exactly one sister record", index.get("count") == 30
          and sum(entry.get("id") == UNIT for entry in index.get("items", [])) == 1)
    if public_evidence is None:
        check("queue waits only for deploy_and_http_verify", item.get("complete") is False
              and item.get("nextActions") == ["deploy_and_http_verify"]
              and sum(bool(value) for value in item["fields"].values()) == 13
              and item["fields"]["publicly_reachable"] is False, item.get("nextActions"))
        check("queue counters keep public completion at 29", work.get("fullyComplete14of14") == 29
              and work.get("fieldTotals", {}).get("publicly_reachable") == 29)
    else:
        check("queue item is complete only with registered live evidence", item.get("complete") is True
              and item.get("nextActions") == [] and all(item["fields"].values()))
        check("queue counters reach 30 only after live evidence", work.get("fullyComplete14of14") == 30
              and work.get("fieldTotals", {}).get("publicly_reachable") == 30)
    check("total and derivation-verified counters remain precise", work.get("totalDeclarations") == 6909
          and work.get("curationRecords") == 30
          and work.get("fieldTotals", {}).get("derivation_verified") == 30
          and work.get("staleCount") == 0)

    serialized = json.dumps(record, ensure_ascii=False) + (ROOT / REVIEW_REL).read_text(encoding="utf-8") \
        + (ROOT / GOLD_REL).read_text(encoding="utf-8")
    check("no private paths or problematic characters in sister artifacts", not re.search(
        r"/[h]ome/|/[t]mp/|/[r]oot/|\u00ad|[\u0400-\u04FF]|[\u3000-\u9FFF\uAC00-\uD7AF]", serialized))

    # Sister-specific browser assertions in addition to the full shared suite.
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
                                             headless=True, args=["--no-sandbox"])
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        page.on("console", lambda msg: report["consoleErrors"].append(msg.text) if msg.type == "error" else None)
        page.on("pageerror", lambda error: report["pageErrors"].append(str(error)))
        page.on("response", lambda response: report["responseErrors"].append(
            f"{response.status} {response.url}") if response.status >= 400 else None)
        page.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        page.wait_for_selector(".step", timeout=60000)
        body = page.locator("body").inner_text()
        source_link = page.locator('a[href*="eigen/ssz/Mathverify/E067B2A3Derivative.lean#L100"]')
        check("browser displays sister item and eigen/ssz source link", UNIT in body and source_link.count() >= 1,
              source_link.count())
        check("browser renders five proof-player steps", page.locator(".step").count() == 5)
        for selector, value in (("#F", 3), ("#q", 5), ("#r", 1), ("#DF", 1), ("#Dq", 0.5)):
            page.locator(selector).evaluate(
                "(el,value)=>{el.value=String(value);el.dispatchEvent(new Event('input',{bubbles:true}));}", value)
        page.wait_for_timeout(150)
        slot = page.locator("#slot-calc").inner_text()
        line = next((line for line in slot.splitlines() if line.startswith("a4(F,q)")), "")
        numbers = re.findall(r"-?\d+(?:\.\d+)?", line)
        check("sister browser parameter check computes a4(3,5)=7.5", numbers and float(numbers[-1]) == 7.5, line)
        page.click("#next")
        page.wait_for_timeout(100)
        check("sister browser player advances to step 2", page.locator(".step.active h3").inner_text().startswith("2."))
        page.screenshot(path=str(out / "desktop.png"), full_page=False)
        report["screenshots"].append("desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_selector(".step", timeout=60000)
        overflow = mobile.evaluate("document.documentElement.scrollWidth - document.documentElement.clientWidth")
        check("sister mobile page has no document overflow", overflow <= 2, overflow)
        check("sister mobile item remains visible", UNIT in mobile.locator("body").inner_text())
        mobile.screenshot(path=str(out / "mobile.png"), full_page=False)
        report["screenshots"].append("mobile.png")
        browser.close()

    if public:
        def fetch(rel):
            request = urllib.request.Request(base + "/" + rel, headers={"Cache-Control": "no-cache",
                                                                         "User-Agent": "sister-qa"})
            return urllib.request.urlopen(request, timeout=40).read()
        remote = json.loads(fetch(CURATION_REL))
        check("public sister record identity and source", remote.get("id") == UNIT
              and remote.get("fullName") == "TotDeriv.a4"
              and remote.get("fullSourceSha256") == FULL_HASH
              and remote.get("detailPage", {}).get("path") == PAGE_REL)
        check("public sister record carries schema 2 and integrity audit", remote.get("review", {}).get("schemaVersion") == 2
              and bool(remote.get("integrityAudit")) and bool(remote.get("derivationVerifiedScope")))
        remote_public = remote.get("publicEvidence")
        check("public record evidence is pending or matches the page during rollout", remote_public is None
              or remote_public.get("contentSha256") == PAGE_SHA)
        check("public sister review is byte-identical", fetch(REVIEW_REL) == (ROOT / REVIEW_REL).read_bytes())
        check("public sister gold set is byte-identical", fetch(GOLD_REL) == (ROOT / GOLD_REL).read_bytes())

    report["ok"] = (all(check["ok"] for check in report["checks"])
                    and not report["consoleErrors"] and not report["pageErrors"] and not report["responseErrors"])
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print("SISTER_QA", report["ok"], len(report["checks"]), "checks; shared=179; base=" + base)
    print("REPORT", out / "report.json")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
