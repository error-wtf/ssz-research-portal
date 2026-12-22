#!/usr/bin/env python3
"""Full local/pre/post QA for endpoint_c_positive-1552b4abf4.

Usage: python3 scripts/qa_rh_endpoint_c_positive_page.py BASE_URL OUT_DIR [local|pre|post]

The builder must regenerate byte-identical bytes and pass its own fail-closed
assertions. Independently, this script recomputes exact rational mathematics,
checks full artifact hashes and drives real Chromium interactions.
"""
from __future__ import annotations

from fractions import Fraction
import contextlib
import hashlib
import html
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import sys
import urllib.error
import urllib.request

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
UNIT = "endpoint_c_positive-1552b4abf4"
PAGE_REL = "proofs/rh-endpoint-c-positive.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/rh-endpoint-c-positive.md"
GOLD_REL = "data/proof-atlas/review/rh-endpoint-c-positive-principles.csv"
EV = "data/proof-atlas/evidence/endpoint_c_positive_132b188d_0bf3722"
PIN_REL = "data/proof-atlas/kernel-exports/endpoint_c_positive.jsonl"
SOURCE_REL = "eigen/riemann/lean-bridge/EndpointBounds.lean"
SOURCE_SHA = "132b188d2643eacb21e025ed2cb0b453256f4257fc6483398126cf0e4c33a430"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
PIN_SHA = "619c4f1e12e7bba1ef4a0ad9d6667e16d87d761931faa958f042192405cf01a9"
RECEIPT_SHA = "196cd0c69e4cc04cc568bf4bb6d57d335dc53aef86f1d5f4027802b46e0d6183"
HISTORY_SHA = "20e136ce4c633478ce366a30e87b421e58d3dd333acc699fcfb35c6d2d437e83"
BLOCK_SHA = "690cd8c09ecbad7320ff2d6eb9709f3ada23e935b3b2b829c0d1b8aed627f727"
CONTROLS_SHA = "499cc0d03f6df72520b1147c0655cbd3c5fcf7196949b4dbd30b1b8aeb5a3e61"
TARGET_REPORT_SHA = "5bebb0d6a963ca127203ea94bd467936789973eb16d53f1efd3538a1e5cceeaa"
INPUTS_SHA = "a2545b856d9b2900666a9995f12e5dec7ea2a58da7058f9ecda14418c6c92f06"
CONTROL_INPUTS_SHA = "4aa6e9374c1e9b7cfbd0879989023a98ddfe883c206538e98c5a1f3657fa6c23"
RAW_SHA = "6b66f1d2f5102fe7bc46d030525f400b665b30e22a49dd850cf97fc81f481269"
EXPECTED_PAGE_SHA = "c2a681cc7ce78560b1dfc508a42853bf0333f99462a04dba3f79773faf16acb7"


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
    page_path = ROOT / PAGE_REL
    page_sha = sha(page_path)
    report = {"unit": UNIT, "base": base, "public": public, "expect": expect,
              "pageSha256": page_sha, "checks": [], "consoleErrors": [],
              "pageErrors": [], "responseErrors": [], "screenshots": [], "ok": False}

    def check(name, condition, detail=""):
        safe_detail = str(detail).replace(str(ROOT), "<portal>").replace(str(ROOT.parent), "<workspace>")
        safe_detail = re.sub(r"/[t]mp/[^\s:]+", "<tmp>", safe_detail)
        safe_detail = re.sub(r"/[r]oot/[^\s:]+", "<root>", safe_detail)
        report["checks"].append({"name": name, "ok": bool(condition), "detail": safe_detail[:500]})
        if not condition:
            report["failure"] = name
        print(("PASS " if condition else "FAIL ") + name + ("" if condition else f" → {safe_detail}"))

    check("frozen page sha", page_sha == EXPECTED_PAGE_SHA, page_sha)
    # Execute every builder assertion and require byte-identical regeneration.
    spec = importlib.util.spec_from_file_location("endpoint_builder", ROOT / "scripts/build_rh_endpoint_c_positive_page.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    build_output = io.StringIO()
    try:
        with contextlib.redirect_stdout(build_output):
            build_rc = module.main()
        build_error = ""
    except Exception as error:
        build_rc = 1
        build_error = str(error)
    check("builder all assertions and byte-identical regeneration",
          build_rc == 0 and sha(page_path) == page_sha, build_error or build_output.getvalue()[-300:])

    # ---------- independent exact rational mathematics ----------
    def div(a: Fraction, b: Fraction) -> Fraction:
        return Fraction(0) if b == 0 else a / b

    def calculate(m: Fraction, beta: Fraction, alpha: Fraction, p0: Fraction):
        d = m - beta
        t1 = div(Fraction(1), d * d)
        rm = div(m, d)
        ra = div(abs(alpha), d)
        bracket = 1 + rm + ra
        ip = div(Fraction(1), p0)
        t2 = ip * bracket * bracket
        return {"d": d, "t1": t1, "rm": rm, "ra": ra, "B": bracket,
                "ip": ip, "t2": t2, "C": t1 + t2}

    F = Fraction
    cases = {
        "basic": ((F(1), F(1, 2), F(0), F(1)), (F(1, 2), F(4), F(3), F(9), F(13))),
        "absneg": ((F(1), F(1, 2), F(-7), F(1)), (F(1, 2), F(4), F(17), F(289), F(293))),
        "abspos": ((F(1), F(1, 2), F(7), F(1)), (F(1, 2), F(4), F(17), F(289), F(293))),
        "docscale": ((F(3, 5), F(1, 2), F(3), F(1, 4)), (F(1, 10), F(100), F(37), F(5476), F(5576))),
        "gap": ((F(1), F(999, 1000), F(0), F(1)), (F(1, 1000), F(1000000), F(1001), F(1002001), F(2002001))),
        "weaker": ((F(-1), F(-2), F(5), F(1)), (F(1), F(1), F(5), F(25), F(26))),
        "p0neg": ((F(2), F(1), F(0), F(-1)), (F(1), F(1), F(3), F(-9), F(-8))),
        "betanonpos": ((F(-1), F(-2), F(0), F(1)), (F(1), F(1), F(0), F(0), F(1))),
        "p0zero": ((F(2), F(1), F(0), F(0)), (F(1), F(1), F(3), F(0), F(1))),
        "meq": ((F(1), F(1), F(7), F(1)), (F(0), F(0), F(1), F(1), F(1))),
    }
    for name, (args, expected) in cases.items():
        got = calculate(*args)
        actual = (got["d"], got["t1"], got["B"], got["t2"], got["C"])
        check(f"math exact preset {name}", actual == expected, (actual, expected))
    for name in ("basic", "absneg", "abspos", "docscale", "gap"):
        args = cases[name][0]
        got = calculate(*args)
        m, beta, alpha, p0 = args
        check(f"math original hypotheses {name}", m > beta > 0 and p0 > 0)
        check(f"math both summands positive {name}", got["t1"] > 0 and got["t2"] > 0 and got["C"] > 0, got)
        check(f"math bracket greater one {name}", got["B"] > 1, got["B"])
        check(f"math stronger lower bound {name}", got["t1"] + got["ip"] < got["C"], got)
    for args in ((F(-1), F(-2), F(0), F(1)), (F(-1), F(-2), F(5), F(1)),
                 (F(1), F(2), F(0), F(1)), (F(2), F(1), F(-3), F(2))):
        got = calculate(*args)
        check(f"math weaker hypotheses conclusion {args}", args[0] != args[1] and args[3] > 0
              and got["t1"] > 0 and got["t2"] >= 0 and got["C"] > 0, got)
    for args in ((F(1), F(1, 2), F(0), F(1)), (F(2), F(1), F(-3), F(2)),
                 (F(3, 5), F(1, 2), F(3), F(1, 4))):
        check(f"math alpha sign invariance {args}", calculate(args[0], args[1], -args[2], args[3])
              == calculate(args[0], args[1], args[2], args[3]))
    check("math p0 negative falsifies conclusion", calculate(F(2), F(1), F(0), F(-1))["C"] == F(-8))
    check("math beta nonpositive second zero but C positive",
          calculate(F(-1), F(-2), F(0), F(1))["t2"] == 0
          and calculate(F(-1), F(-2), F(0), F(1))["C"] == 1)
    check("math p0 zero totalized not mathematical", calculate(F(2), F(1), F(0), F(0))["C"] == 1)
    check("math m equals beta totalized not mathematical", calculate(F(1), F(1), F(7), F(1))["C"] == 1)
    check("math gap blowup exact", calculate(F(1), F(999, 1000), F(0), F(1))["C"] == F(2002001))

    # ---------- independent artifact and hash checks ----------
    ev = ROOT / EV
    nc = ev / "negative-controls"
    inputs = json.loads((ev / "reproduction-inputs.json").read_text(encoding="utf-8"))
    check("target fixed inputs hash", sha(ev / "reproduction-inputs.json") == INPUTS_SHA)
    check("control fixed inputs hash", sha(nc / "reproduction-inputs.json") == CONTROL_INPUTS_SHA)
    check("pin hash", sha(ROOT / PIN_REL) == PIN_SHA)
    records = [json.loads(line) for line in (ROOT / PIN_REL).read_text().splitlines() if line.startswith("{")]
    check("pin single record", len(records) == 1)
    rec = records[0]
    check("pin identity", rec["name"] == "endpoint_C_positive" and rec["module"] == "EndpointBounds"
          and rec["kind"] == "theorem" and not rec["isPrivate"] and not rec["isInternal"])
    check("pin exact kernel type", rec["elaboratedType"] == inputs["acceptance"]["elaboratedTypeExact"]
          and "GT.gt m β" in rec["elaboratedType"] and "Real.instLT.lt" in rec["elaboratedType"])
    check("pin dependency counts", len(rec["typeDeps"]) == 32 and len(rec["proofDeps"]) == 233,
          (len(rec["typeDeps"]), len(rec["proofDeps"])))
    check("pin axiom whitelist", rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"])
    check("pin required direct components", all(dep in rec["proofDeps"] for dep in inputs["acceptance"]["requireProofDeps"]))
    check("pin forbidden self sibling exp log", all(dep not in rec["proofDeps"] for dep in inputs["acceptance"]["forbidProofDeps"]))
    runs = [json.loads((ev / f"run{i}/reproduction.json").read_text()) for i in (1, 2)]
    check("target runs identical and report hash", runs[0] == runs[1] and sha(ev / "run1/reproduction.json") == TARGET_REPORT_SHA)
    check("target runs ok pin noSorry", all(r["ok"] and r["recordEqualsPin"] and r["noSorryAx"] for r in runs))
    check("target runs record and exits", all(r["targetRecord"] == rec and r["recordCount"] == 2
          and r["exitCodes"] == {"compile": 0, "kernelExport": 0, "axiomProbe": 0} for r in runs))
    check("target probe 2/2 target first", all(r["axiomProbe"]["coveredCount"] == 2
          and r["axiomProbe"]["targetFirst"] and r["axiomProbe"]["noSorryAx"] for r in runs))
    for name in ("AxiomProbe.lean", "compile.log", "kernel-export.raw.log", "axiom-probe.log", "target.jsonl", "reproduction.json"):
        check(f"target run1/run2 byte-identical {name}", (ev / "run1" / name).read_bytes() == (ev / "run2" / name).read_bytes())
    check("target olean hashes identical", runs[0]["artifactSha256"]["targetOlean"] == runs[1]["artifactSha256"]["targetOlean"])
    raw = (ev / "run1/kernel-export.raw.log").read_bytes()
    raw_lines = raw.decode().splitlines()
    raw_records = [json.loads(line) for line in raw_lines if line.startswith("{")]
    check("raw full hash framing and records", len(raw) == 14261 and sha(ev / "run1/kernel-export.raw.log") == RAW_SHA
          and raw_lines[0] == "KERNEL_EXPORT_BEGIN" and raw_lines[-1] == "KERNEL_EXPORT_END 2" and len(raw_records) == 2)
    check("raw target equals pin", [r for r in raw_records if r.get("name") == "endpoint_C_positive"] == [rec])
    check("raw identical preliminary and fixed basis", raw == (ev / "preliminary-pin-creation/kernel-export.raw.log").read_bytes()
          == (ev / "preliminary-type-mismatch/kernel-export.raw.log").read_bytes()
          and inputs["fixedExpectationBasis"]["sha256"] == RAW_SHA)
    check("preliminary pin not official", json.loads((ev / "preliminary-pin-creation/reproduction.json").read_text())["recordEqualsPin"] is False)
    check("compile and probe logs", (ev / "run1/compile.log").read_text().rstrip().endswith("ENDE 0")
          and "sorryAx" not in (ev / "run1/axiom-probe.log").read_text()
          and len([x for x in (ev / "run1/axiom-probe.log").read_text().splitlines() if "depends on axioms" in x]) == 2)

    control_runs = [json.loads((nc / f"run{i}/reproduction.json").read_text()) for i in (1, 2)]
    control_inputs = json.loads((nc / "reproduction-inputs.json").read_text())
    check("control runs identical and report hash", control_runs[0] == control_runs[1] and sha(nc / "run1/reproduction.json") == CONTROLS_SHA)
    check("control 15 actual examples", all(r["ok"] and r["noSorryAx"] and len(r["examples"]) == 15
          and len(set(r["examples"])) == 15 and r["examples"] == control_inputs["controls"]["expectedExamples"]
          and r["axiomProbe"]["coveredCount"] == 15 for r in control_runs))
    check("control exits and whitelist", all(r["exitCodes"] == {"compile": 0, "axiomProbe": 0}
          and set(r["axiomProbe"]["allowedAxioms"]) == {"Classical.choice", "Quot.sound", "propext"} for r in control_runs))
    for name in ("AxiomProbe.lean", "compile.log", "axiom-probe.log", "reproduction.json"):
        check(f"control run1/run2 byte-identical {name}", (nc / "run1" / name).read_bytes() == (nc / "run2" / name).read_bytes())
    check("control olean hashes identical", control_runs[0]["artifactSha256"]["controlsOlean"] == control_runs[1]["artifactSha256"]["controlsOlean"])
    controls_source = (nc / "NegativeControls.lean").read_text()
    check("controls independent imports and references", "import Mathlib" in controls_source
          and "import EndpointBounds" not in controls_source
          and all(x not in controls_source for x in ("endpoint_C_positive", "exp_bound_small", "Real.exp", "Real.log")))
    check("control preliminary failure preserved and sanitized", (nc / "preliminary-noncomputable-failure.log").is_file()
          and not re.search(r"/[h]ome/|/[r]oot/|/[t]mp/", (nc / "preliminary-noncomputable-failure.log").read_text()))
    check("superseded hygiene candidates explicit", (nc / "superseded-prepublic-hygiene/README.md").is_file()
          and "publicHygiene" in control_inputs)

    history = json.loads((ev / "history-verification.json").read_text())
    check("history report hash", sha(ev / "history-verification.json") == HISTORY_SHA)
    check("history path explicit three snapshots", len(history["results"]) == 3
          and [x["pathRelation"] for x in history["results"]] == ["earlier_byte_identical_blob_at_different_path",
          "exact_target_path_introduced", "exact_target_path_head"]
          and history["exactTargetPathIntroducingCommitCount"] == 1)
    check("history source and block identity scoped", history["allTargetBlocksByteIdentical"]
          and history["allSnapshotSourceFilesByteIdentical"] and history["exactTargetPathStatesByteIdentical"])
    snapshot_ok = True
    for snap in history["snapshots"]:
        path = ROOT / snap["path"]
        data = path.read_bytes()
        block = b"".join(data.splitlines(keepends=True)[17:30])
        snapshot_ok = snapshot_ok and sha(path) == snap["sha256"] and len(data) == 2413 and len(block) == 688 \
            and hashlib.sha256(block).hexdigest() == BLOCK_SHA == snap["blockSha256"]
    check("history snapshots full hash and block", snapshot_ok)
    check("history duplicates tracked scope", len(history["duplicatesAtHead"]) == 4
          and [x["trackedAtHead"] for x in history["duplicatesAtHead"]] == [True, True, True, False]
          and all(x["byteIdenticalToTarget"] for x in history["duplicatesAtHead"]))
    check("external blob not claimed verified", "nicht gefetcht" in history["externalProvenanceNote"])

    receipt = json.loads((ev / "receipt.json").read_text())
    check("receipt hash and links", sha(ev / "receipt.json") == RECEIPT_SHA
          and receipt["kernelExport"]["pinSha256"] == PIN_SHA
          and receipt["reproduction"]["reportSha256"] == TARGET_REPORT_SHA
          and receipt["negativeControls"]["reportSha256"] == CONTROLS_SHA
          and receipt["historyVerification"]["sha256"] == HISTORY_SHA)
    receipt_ok = len(receipt["artifactIndex"]) == 55
    for item in receipt["artifactIndex"]:
        path = ROOT / item["path"]
        receipt_ok = receipt_ok and path.is_file() and sha(path) == item["sha256"] and path.stat().st_size == item["bytes"]
    check("receipt all 55 artifact hashes", receipt_ok)
    source_path = ROOT.parent / "beweise-repo" / SOURCE_REL
    source_bytes = source_path.read_bytes()
    source = source_bytes.decode()
    check("source hash and target block", sha(source_path) == SOURCE_SHA and len(source_bytes) == 2413
          and hashlib.sha256(b"".join(source_bytes.splitlines(keepends=True)[17:30])).hexdigest() == BLOCK_SHA)
    page_text = page_path.read_text()
    blocks = re.findall(r"<details><summary>Gesamte Quelle anzeigen</summary><pre>(.*?)</pre></details>", page_text, re.S)
    check("embedded full source byte-exact", len(blocks) == 1 and html.unescape(blocks[0]) == source)
    inline = [s for s in re.findall(r"<script(?:\s[^>]*)?>(.*?)</script>", page_text, re.S) if s.strip()]
    check("single inline script and no markers", len(inline) == 1 and "@@" not in page_text)

    # ---------- curation record and queue state ----------
    curation = json.loads((ROOT / CURATION_REL).read_text())
    check("curation id/fullName", curation["id"] == UNIT and curation["fullName"] == "endpoint_C_positive")
    check("curation source hashes", curation["fullSourceSha256"] == SOURCE_SHA and curation["sourceHash"] == SOURCE_SHA[:16])
    expected_review_status = "pending" if expect == "local" else "verified"
    check("curation review schema 2 and mode status", curation["review"]["schemaVersion"] == 2
          and curation["review"]["status"] == expected_review_status)
    check("curation derivationVerifiedScope non-empty", isinstance(curation.get("derivationVerifiedScope"), str)
          and bool(curation["derivationVerifiedScope"].strip()))
    check("curation derivationVerified matches mode", curation.get("derivationVerified") is (expect != "local"))
    audit = curation.get("integrityAudit", {})
    expected_open = ["F2-full-local-QA"] if expect == "local" else []
    check("curation integrityAudit complete for mode", audit.get("schemaVersion") == 1
          and audit.get("status") == expected_review_status and audit.get("openFindings") == expected_open
          and audit.get("policy") == "docs/SCIENTIFIC_INTEGRITY.md" and audit.get("report") == REVIEW_REL
          and audit.get("goldSet") == GOLD_REL and bool(audit.get("auditor", "").strip())
          and bool(audit.get("checkedAt", "").strip()))
    check("curation detailPage/player/visualization anchors", curation["detailPage"]["path"] == PAGE_REL
          and curation["detailPage"]["anchor"] == "theorem-detail" and curation["proofPlayer"]["anchor"] == "proof-player"
          and curation["visualization"]["anchor"] == "visualization")
    queue = json.loads((ROOT / "data/proof-atlas/queue-items.json").read_text())
    item = next((it for it in queue["items"] if it.get("id") == UNIT), None)
    check("queue unit present", item is not None, UNIT)
    assert item is not None
    flags = item["fields"]
    if expect == "post":
        check("public queue item complete 14/14", item["complete"] is True and all(flags.values()) and item["nextActions"] == [], flags)
        pe = curation.get("publicEvidence")
        check("public publicEvidence registered", isinstance(pe, dict) and pe.get("httpStatus") == 200
              and pe.get("contentSha256") == page_sha and pe.get("sourceHash") == SOURCE_SHA[:16], pe)
    elif expect == "pre":
        check("pre-deploy publicEvidence null", curation.get("publicEvidence") is None)
        check("pre-deploy queue 13/14 only publicly_reachable open",
              flags == {k: (k != "publicly_reachable") for k in flags} and item["complete"] is False, flags)
    else:
        check("local pending publicEvidence null", curation.get("publicEvidence") is None)
        check("local pending queue incomplete and not public", item["complete"] is False
              and flags.get("publicly_reachable") is False, flags)

    # ---------- HTTP artifact availability and served bytes ----------
    artifact_rels = (
        PAGE_REL, PIN_REL, CURATION_REL, REVIEW_REL, GOLD_REL,
        f"{EV}/receipt.json", f"{EV}/reproduction-inputs.json", f"{EV}/history-verification.json", f"{EV}/history/README.md",
        f"{EV}/history/44bb88e.EndpointBounds.lean", f"{EV}/history/7b90f3a.EndpointBounds.lean", f"{EV}/history/HEAD.EndpointBounds.lean",
        f"{EV}/run1/compile.log", f"{EV}/run1/axiom-probe.log", f"{EV}/run1/kernel-export.raw.log",
        f"{EV}/run1/reproduction.json", f"{EV}/run1/target.jsonl", f"{EV}/run2/reproduction.json",
        f"{EV}/preliminary-pin-creation/reproduction.json", f"{EV}/preliminary-type-mismatch/kernel-export.raw.log",
        f"{EV}/negative-controls/NegativeControls.lean", f"{EV}/negative-controls/reproduction-inputs.json",
        f"{EV}/negative-controls/README.md", f"{EV}/negative-controls/preliminary-noncomputable-failure.log",
        f"{EV}/negative-controls/run1/compile.log", f"{EV}/negative-controls/run1/axiom-probe.log",
        f"{EV}/negative-controls/run1/reproduction.json", f"{EV}/negative-controls/run2/reproduction.json",
        f"{EV}/negative-controls/superseded-prepublic-hygiene/README.md",
        "scripts/reproduce_endpoint_c_positive_unit.py", "scripts/reproduce_endpoint_c_positive_negative_controls.py",
        "scripts/build_rh_endpoint_c_positive_page.py", "scripts/qa_rh_endpoint_c_positive_page.py",
        "data/proof-atlas/curation-index.json", "data/proof-atlas/work-queue.json",
    )
    for rel in artifact_rels:
        status, body = fetch(base, rel)
        check(f"http 200 {rel}", status == 200, status)
        if status == 200 and (ROOT / rel).is_file():
            check(f"served byte-identical {rel}", hashlib.sha256(body).hexdigest() == sha(ROOT / rel))
        if rel == CURATION_REL and status == 200 and expect == "post":
            served = json.loads(body)
            check("served publicEvidence consistent", (served.get("publicEvidence") or {}).get("contentSha256") == page_sha)

    # ---------- real browser interaction ----------
    with sync_playwright() as p:
        browser = p.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
                                    headless=True, args=["--no-sandbox"])
        page = browser.new_page(viewport={"width": 1280, "height": 900})
        page.on("console", lambda m: report["consoleErrors"].append(m.text) if m.type == "error" else None)
        page.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        page.on("response", lambda r: report["responseErrors"].append(f"{r.status} {r.url}") if r.status >= 400 else None)
        page.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        check("title theorem id", "endpoint_C_positive" in page.title())
        check("header theorem detail", page.locator("#theorem-detail h1 code").inner_text() == "endpoint_C_positive")
        check("source sha visible", SOURCE_SHA in page.inner_text("#theorem-detail"))
        check("kernel normal type visible", "GT.gt" in page.inner_text("main") and "Real.instLT.lt" in page.inner_text("main"))
        check("five honest player steps", page.locator(".proof-player article.step").count() == 5)
        check("full source and dependency details", page.locator("text=Gesamte Quelle anzeigen").count() == 1
              and page.locator("text=typeDeps").count() >= 1 and page.locator("text=proofDeps").count() >= 1)
        check("atlas and sibling crosslinks", page.locator("a[href*='endpoint_c_positive-1552b4abf4']").count() >= 1
              and page.locator("a[href*='exp_bound_small-0fd7029226']").count() >= 1)
        check("scientific boundaries and English present", "kein" in page.inner_text("main").lower()
              and "Riemann Hypothesis" in page.inner_text("main") and "English documentation" in page.inner_text("main"))
        check("weaker hypotheses and totalization explained", "control_weaker_hypotheses_conclusion" in page.inner_text("main")
              and "Totalisierung" in page.inner_text("main") and "undefiniert" in page.inner_text("main"))

        def calc():
            return page.inner_text("#calc")

        expected = {
            "basic": ("T₁=4, B=3, T₂=9, C=13", "C = 13", True),
            "absneg": ("T₁=4, B=17, T₂=289, C=293", "C = 293", True),
            "abspos": ("T₁=4, B=17, T₂=289, C=293", "C = 293", True),
            "docscale": ("T₁=100, B=37, T₂=5476, C=5576", "C = 5576", True),
            "gap": ("T₁=1000000, B=1001, T₂=1002001, C=2002001", "C = 2002001", True),
            "weaker": ("T₁=1, B=5, T₂=25, C=26", "C = 26", False),
            "p0neg": ("T₁=1, B=3, T₂=-9, C=-8", "C = -8", False),
            "betanonpos": ("T₁=1, B=0, T₂=0, C=1", "C = 1", False),
            "p0zero": ("T₁=1, B=3, T₂=0, C=1", "C = 1", False),
            "meq": ("T₁=0, B=1, T₂=1, C=1", "C = 1", False),
        }
        for name, (exact, cvalue, valid) in expected.items():
            page.click(f'[data-preset="{name}"]')
            text = calc()
            check(f"viz exact preset {name}", exact in text, text)
            check(f"viz rounded C value {name}", page.inner_text("#c-value") == cvalue, page.inner_text("#c-value"))
            check(f"viz original applicability {name}", f"Originaltheorem anwendbar: {str(valid).lower()}" in text, text)
            check(f"viz no undefined or NaN {name}", "undefined" not in text and "NaN" not in text, text)
            check(f"viz exact prefix {name}", ("exakt (rationales Preset):" in text)
                  if name not in ("p0zero", "meq") else ("exakt (Lean-totalisiert):" in text), text)
            if valid:
                check(f"viz stronger bound live {name}", "C>T₁+1/p₀: true" in text
                      and "beide Summanden strikt positiv: true" in text, text)
        page.click('[data-preset="p0neg"]')
        check("viz p0 negative conclusion false", "berechneter Wert C>0: false" in calc()
              and page.get_attribute("#term2-bar", "fill") == "#ff7b72"
              and page.get_attribute("#term1-bar", "fill") == "#7ee2a8")
        page.click('[data-preset="betanonpos"]')
        check("viz beta nonpositive second zero", "beide Summanden strikt positiv: false" in calc()
              and "berechneter Wert C>0: true" in calc() and page.get_attribute("#term2-bar", "fill") == "#8ea4c7")
        for name in ("p0zero", "meq"):
            page.click(f'[data-preset="{name}"]')
            check(f"viz totalized warning {name}", "mathematisch definiert (d≠0 und p₀≠0): false" in calc()
                  and "Lean-Totalisierung: Division durch 0" in calc()
                  and "Originaltheorem anwendbar: false" in calc(), calc())
        page.click('[data-preset="basic"]')
        check("viz initial basic component values", page.inner_text("#term1-value") == "T₁ = 4"
              and page.inner_text("#term2-value") == "T₂ = 9" and page.inner_text("#bracket-value") == "3"
              and float(page.get_attribute("#term1-bar", "width")) > 0 and float(page.get_attribute("#term2-bar", "width")) > 0)
        page.locator("#alpha").fill("7")
        page.locator("#alpha").dispatch_event("input")
        check("viz free alpha positive", "C=T₁+T₂=293" in calc() and "exakt (" not in calc(), calc())
        page.locator("#alpha").fill("-7")
        page.locator("#alpha").dispatch_event("input")
        check("viz free alpha negative sign invariance", "C=T₁+T₂=293" in calc() and "exakt (" not in calc(), calc())
        page.click('[data-preset="basic"]')
        page.locator("#p0").fill("2")
        page.locator("#p0").dispatch_event("input")
        check("viz free p0 scale", "T₂=(1/p₀)·B²=4.5" in calc() and "C=T₁+T₂=8.5" in calc(), calc())
        page.locator("#p0").fill("0")
        page.locator("#p0").dispatch_event("input")
        check("viz free p0 zero totalized", "mathematisch definiert (d≠0 und p₀≠0): false" in calc()
              and "C=T₁+T₂=4" in calc() and "Originaltheorem anwendbar: false" in calc(), calc())
        page.locator("#p0").fill("-1")
        page.locator("#p0").dispatch_event("input")
        check("viz free p0 negative counterexample", "C=T₁+T₂=-5" in calc() and "berechneter Wert C>0: false" in calc(), calc())
        page.click('[data-preset="basic"]')
        page.locator("#beta").fill("1")
        page.locator("#beta").dispatch_event("input")
        check("viz free m equals beta", "mathematisch definiert (d≠0 und p₀≠0): false" in calc()
              and "C=T₁+T₂=1" in calc() and "Originaltheorem anwendbar: false" in calc(), calc())

        check("player initial count", page.inner_text("#step-count") == "Schritt 1/5")
        check("player step1 formula sync", page.inner_text("#step-formula").startswith("Schritt 1"))
        for step in range(2, 6):
            page.click("#next")
            check(f"player next {step}", page.inner_text("#step-count") == f"Schritt {step}/5"
                  and page.inner_text("#step-formula").startswith(f"Schritt {step}"))
        page.click("#next")
        check("player next clamped at 5", page.inner_text("#step-count") == "Schritt 5/5")
        page.click("#prev")
        check("player prev", page.inner_text("#step-count") == "Schritt 4/5")
        page.locator("#step-slider").fill("0")
        page.locator("#step-slider").dispatch_event("input")
        check("player slider reset", page.inner_text("#step-count") == "Schritt 1/5")
        page.click("#play")
        check("player play toggles pause", "Pause" in page.inner_text("#play"))
        page.click("#play")
        check("player pause toggles back", "Automatisch" in page.inner_text("#play"))
        page.click("#reset")
        check("player reset button", page.inner_text("#step-count") == "Schritt 1/5")
        page.click('[data-preset="p0neg"]')
        check("player live hypotheses invalid", "live: nicht erfüllt" in page.inner_text("#proof-h3")
              and "live: nicht erfüllt" in page.inner_text("#proof-conclusion"))
        page.click('[data-preset="basic"]')
        page.screenshot(path=str(out / "desktop.png"), full_page=True)
        report["screenshots"].append("desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        mobile.on("console", lambda m: report["consoleErrors"].append(m.text) if m.type == "error" else None)
        mobile.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        mobile.on("response", lambda r: report["responseErrors"].append(f"{r.status} {r.url}") if r.status >= 400 else None)
        mobile.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        mobile.click('[data-preset="gap"]')
        check("mobile exact gap and rounding", "C=2002001" in mobile.inner_text("#calc")
              and mobile.inner_text("#c-value") == "C = 2002001")
        overflow = mobile.evaluate("document.documentElement.scrollWidth - document.documentElement.clientWidth")
        check("mobile no horizontal overflow", overflow <= 1, overflow)
        mobile.click("#next")
        check("mobile player works", mobile.inner_text("#step-count") == "Schritt 2/5")
        mobile.click('[data-preset="p0zero"]')
        check("mobile totalization works", "mathematisch definiert (d≠0 und p₀≠0): false" in mobile.inner_text("#calc"))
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
