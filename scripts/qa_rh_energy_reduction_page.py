#!/usr/bin/env python3
"""Independent artifact and Chromium QA for energy_reduction-1aed8cb6e3.

Usage: python3 -B scripts/qa_rh_energy_reduction_page.py BASE_URL OUT_DIR [local|pre|post]
Numerical samples and browser checks never count as a new Lean proof or Nanoda replay.
"""
from __future__ import annotations

import hashlib
import html
import json
import os
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
UNIT = "energy_reduction-1aed8cb6e3"
PAGE_REL = "proofs/rh-energy-reduction.html"
SOURCE_REL = "eigen/riemann/lean-bridge/EnergyReduction.lean"
SOURCE_SHA = "eda102a09c30872785cfb20bf5484b6c8aee7e8f573d0276a31a4f62057a9333"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
PIN_REL = "data/proof-atlas/kernel-exports/energy_reduction.jsonl"
PIN_SHA = "3f7dabd4937a2927579fdfde43d44f65673b32dad6c8429be7e684bd708d95f7"
EV_REL = "data/proof-atlas/evidence/energy_reduction_1aed8cb6e3_0bf3722"
EVIDENCE_SHA = "bebc3d0c08f7be1e08952894b176d5840540fb1707f36fad89bf162d78ae661c"
HISTORY_SHA = "384ba5c816f0bc9063f46f1c90f88abd0104dd6b5a9f65ab59ef204922dc44b9"
RUN_SHA = "2bc90926dd4cfe9e1501842c4876ed367249c79a6892c5952699321a05ecbcb8"
CONTROL_SHA = "416f5d0a4b4e8fa01cb5cc5b448172b7908f962dd0f828e60ed7448da5475a1f"
BLOCK_SHA = "916950655fa389cb546810da5241246ec12dd9f70cecd8c17474232e0751598a"
OLEAN_SHA = "28e23428465b9cb83eec6838008745a370a9e4bd7d9e10001058d6eae4a55ec2"
QA_REVISION = "energy-reduction-qa-script-r4-normalized-svg-readouts"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fetch(base: str, rel: str) -> tuple[int, bytes]:
    try:
        with urllib.request.urlopen(f"{base}/{rel}", timeout=30) as response:
            return response.status, response.read()
    except urllib.error.HTTPError as error:
        return error.code, error.read()
    except urllib.error.URLError as error:
        return 0, str(error).encode("utf-8", errors="replace")


def calculate(args: tuple[Fraction, ...]) -> dict[str, Fraction]:
    a, p, dap, h, e, hp, phi = args
    lhs = dap - 2 * a * p * phi
    rhs = e * hp
    return {"hprod": a * p - h, "hdap": dap - (e * hp + 2 * phi * h),
            "cancelH": 2 * phi * h, "cancelAP": 2 * a * p * phi,
            "lhs": lhs, "rhs": rhs, "residual": lhs - rhs}


def main() -> int:
    if len(sys.argv) < 3:
        print("usage: qa_rh_energy_reduction_page.py BASE_URL OUT_DIR [local|pre|post]", file=sys.stderr)
        return 2
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    mode = sys.argv[3] if len(sys.argv) > 3 else "local"
    assert mode in {"local", "pre", "post"}
    page_path = ROOT / PAGE_REL
    report: dict = {
        "unit": UNIT, "base": base, "mode": mode, "public": base.startswith("https://"),
        "sourceCommit": COMMIT, "pageSha256": sha(page_path), "pinSha256": sha(ROOT / PIN_REL),
        "qaRevision": QA_REVISION, "qaScriptSha256": sha(Path(__file__).resolve()),
        "builderSha256": sha(ROOT / "scripts/build_rh_energy_reduction_page.py"),
        "evidenceSha256": EVIDENCE_SHA,
        "checks": [], "consoleErrors": [], "pageErrors": [], "responseErrors": [],
        "screenshots": [], "ok": False,
    }

    def safe(detail: object) -> str:
        text = str(detail)
        return text.replace(str(ROOT), "<portal>").replace(str(ROOT.parent), "<private-root>")[:800]

    def check(name: str, condition: bool, detail: object = "") -> None:
        report["checks"].append({"name": name, "ok": bool(condition), "detail": safe(detail)})

    # ---------- pinned source and formal evidence ----------
    repo = ROOT.parent / "beweise-repo"
    source_path = repo / SOURCE_REL
    source_bytes = source_path.read_bytes()
    source = source_bytes.decode("utf-8")
    check("source sha256", sha(source_path) == SOURCE_SHA)
    check("source byte length", len(source_bytes) == 1816, len(source_bytes))
    head = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    check("source HEAD pin", head == COMMIT, head)
    theorem_bytes = b"".join(source_bytes.splitlines(keepends=True)[21:29])
    check("theorem block bytes", len(theorem_bytes) == 364, len(theorem_bytes))
    check("theorem block sha256", hashlib.sha256(theorem_bytes).hexdigest() == BLOCK_SHA)
    theorem_source = theorem_bytes.decode("utf-8")
    check("theorem source exact heading", theorem_source.startswith("theorem energy_reduction {A P dAP H E h' φ' : ℝ}"))
    check("theorem source exact tactics", all(token in theorem_source for token in
          ("rw [hdAP]", "linear_combination -(2 * φ') * hprod", "_ = E * h' := by ring")))

    pin_path = ROOT / PIN_REL
    check("pin sha256", sha(pin_path) == PIN_SHA)
    pin_lines = pin_path.read_text(encoding="utf-8").splitlines()
    check("pin markers", pin_lines[0] == "KERNEL_EXPORT_BEGIN" and pin_lines[-1] == "KERNEL_EXPORT_END 1")
    records = [json.loads(line) for line in pin_lines if line.startswith("{")]
    check("pin exactly one record", len(records) == 1)
    rec = records[0]
    check("pin declaration identity", rec["name"] == "energy_reduction" and rec["module"] == "EnergyReduction"
          and rec["kind"] == "theorem" and not rec["isPrivate"] and not rec["isInternal"])
    check("pin dependency counts", len(rec["typeDeps"]) == 18 and len(rec["proofDeps"]) == 127,
          (len(rec["typeDeps"]), len(rec["proofDeps"])))
    check("pin axiom whitelist", rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"])
    check("pin no sorryAx", "sorryAx" not in rec["axioms"])
    check("pin elaborated normal type", all(token in rec["elaboratedType"] for token in
          ("∀ {A P dAP H E h' φ' : Real}", "Eq (instHMul.hMul A P) H", "instHSub.hSub dAP", "instHMul.hMul E h'")))
    for dep in ("Eq.mpr", "congrArg", "Mathlib.Tactic.LinearCombination.eq_of_eq",
                "Mathlib.Tactic.LinearCombination.mul_const_eq", "Mathlib.Tactic.LinearCombination.eq_rearrange",
                "Mathlib.Tactic.Ring.of_eq"):
        check(f"pin required proof dependency {dep}", dep in rec["proofDeps"])
    for dep in ("energy_reduction", "weighted_split", "RiemannHypothesis", "Real.exp", "Real.log", "deriv"):
        check(f"pin forbidden proof dependency {dep}", dep not in rec["proofDeps"])

    ev = ROOT / EV_REL
    check("evidence sha256", sha(ev / "source-record.json") == EVIDENCE_SHA)
    check("history sha256", sha(ev / "history-verification.json") == HISTORY_SHA)
    evidence = json.loads((ev / "source-record.json").read_text(encoding="utf-8"))
    inputs = json.loads((ev / "reproduction-inputs.json").read_text(encoding="utf-8"))
    check("fixed inputs frozen before official runs", inputs.get("officialStatus") == "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2")
    check("fixed exact elaborated type", inputs["acceptance"]["elaboratedTypeExact"] == rec["elaboratedType"])
    check("evidence record deep-equal flag", evidence.get("recordsDeepEqual") is True)
    check("evidence fresh-official status", evidence.get("evidenceStatus") == "FRESH_TWO_OFFICIAL_LEAN_COMPILES_KERNEL_EXPORT_AND_AXIOM_PROBES_PLUS_TWO_CONTROL_RUNS")
    check("evidence pin binding", evidence["pin"]["sha256"] == PIN_SHA and evidence["pin"]["path"] == PIN_REL)
    check("evidence type binding", evidence["record"]["elaboratedType"] == rec["elaboratedType"])
    check("evidence block binding", evidence["theoremBlockSha256"] == BLOCK_SHA and evidence["theoremBlockBytes"] == 364)
    check("evidence no formal consumer overclaim", evidence["consumerScan"]["formalConsumerOrImportFound"] is False
          and len(evidence["consumerScan"]["moduleReferenceLines"]) == 4)
    run_reports = []
    for run in ("run1", "run2"):
        report_path = ev / run / "reproduction.json"
        check(f"{run} report sha256", sha(report_path) == RUN_SHA)
        reproduction = json.loads(report_path.read_text(encoding="utf-8"))
        run_reports.append(reproduction)
        check(f"{run} official report ok", reproduction.get("ok") is True and reproduction.get("recordEqualsPin") is True
              and reproduction.get("noSorryAx") is True)
        check(f"{run} source revision binding", reproduction.get("sourceSha256") == SOURCE_SHA
              and reproduction.get("sourceCommit") == COMMIT)
        check(f"{run} exit codes", reproduction.get("exitCodes") == {"compile": 0, "kernelExport": 0, "axiomProbe": 0})
        check(f"{run} target record equals pin", reproduction.get("targetRecord") == rec)
        check(f"{run} complete target-first probe", reproduction["axiomProbe"]["coveredCount"] == 2
              and reproduction["axiomProbe"]["targetFirst"] is True)
        control_path = ev / "negative-controls" / run / "reproduction.json"
        check(f"{run} controls report sha256", sha(control_path) == CONTROL_SHA)
        control = json.loads(control_path.read_text(encoding="utf-8"))
        check(f"{run} controls ok", control.get("ok") is True and control.get("targetPinSha256") == PIN_SHA)
        check(f"{run} three altered-statement counterexamples", len(control.get("counterexamples", [])) == 3)
        check(f"{run} contamination detected and rejected", control["contamination"]["detected"] is True
              and control["contamination"]["whitelistRejected"] is True)
        check(f"{run} sorry rejected", control["sorryControl"]["strictCompileRejected"] is True
              and control["sorryControl"]["oleanProduced"] is False)
        check(f"{run} mutated target rejected", control["brokenTarget"]["strictCompileRejected"] is True
              and control["brokenTarget"]["oleanProduced"] is False)
    check("official records deep equal", run_reports[0]["targetRecord"] == run_reports[1]["targetRecord"] == rec)
    check("official olean hashes identical", run_reports[0]["artifactSha256"]["targetOlean"]
          == run_reports[1]["artifactSha256"]["targetOlean"] == OLEAN_SHA)
    for name in ("AxiomProbe.lean", "compile.log", "kernel-export.raw.log", "axiom-probe.log", "target.jsonl", "reproduction.json"):
        check(f"official artifact byte-identical {name}", (ev / "run1" / name).read_bytes() == (ev / "run2" / name).read_bytes())
    control_files = sorted(path.name for path in (ev / "negative-controls" / "run1").iterdir() if path.is_file())
    for name in control_files:
        check(f"control artifact byte-identical {name}", (ev / "negative-controls" / "run1" / name).read_bytes()
              == (ev / "negative-controls" / "run2" / name).read_bytes())
    check("technical summary failure preserved", (ev / "finalize-attempt-01.json").is_file()
          and json.loads((ev / "finalize-attempt-01.json").read_text())["status"] == "FAILED_TECHNICAL_PATH_NORMALIZATION")

    history = json.loads((ev / "history-verification.json").read_text(encoding="utf-8"))
    check("history block binding", history.get("theoremBlockSha256") == BLOCK_SHA and history.get("theoremBlockBytes") == 364)
    check("history three snapshots", len(history.get("results", [])) == 3)
    for result in history.get("results", []):
        snapshot = ROOT / result["snapshot"]["path"]
        data = snapshot.read_bytes()
        block = b"".join(data.splitlines(keepends=True)[21:29])
        check(f"history snapshot {result['commit'][:7]}", sha(snapshot) == result["snapshot"]["sha256"] == SOURCE_SHA
              and hashlib.sha256(block).hexdigest() == BLOCK_SHA and result["targetBlockByteIdentical"] is True)

    # ---------- independent exact-rational fixtures ----------
    def F(value: str | int) -> Fraction:
        return Fraction(value)
    fixtures = {
        "standard": tuple(map(F, ("2", "3", "167", "6", "5", "7", "11"))),
        "negative": tuple(map(F, ("-2", "3", "-167", "-6", "5", "-7", "11"))),
        "zero": tuple(map(F, ("0", "0", "0", "0", "0", "0", "0"))),
        "fraction": (F("1/2"), F(-4), F(13), F(-2), F("5/4"), F(8), F("-3/4")),
        "brokenProduct": tuple(map(F, ("2", "3", "145", "5", "5", "7", "11"))),
        "brokenDerivative": tuple(map(F, ("2", "3", "166", "6", "5", "7", "11"))),
        "alteredCoefficient": tuple(map(F, ("1", "1", "4", "1", "1", "1", "1"))),
    }
    got = {name: calculate(args) for name, args in fixtures.items()}
    expected = {
        "standard": (0, 0, 132, 132, 35, 35, 0),
        "negative": (0, 0, -132, -132, -35, -35, 0),
        "zero": (0, 0, 0, 0, 0, 0, 0),
        "fraction": (0, 0, 3, 3, 10, 10, 0),
        "brokenProduct": (1, 0, 110, 132, 13, 35, -22),
        "brokenDerivative": (0, -1, 132, 132, 34, 35, -1),
        "alteredCoefficient": (0, 1, 2, 2, 2, 1, 1),
    }
    for name, values in expected.items():
        actual = tuple(got[name][key] for key in ("hprod", "hdap", "cancelH", "cancelAP", "lhs", "rhs", "residual"))
        check(f"exact rational fixture {name}", actual == tuple(F(v) for v in values), actual)
    # Independent literal counterexamples from the Lean control source.
    check("counterexample without hprod arithmetic", F(3) - 2 * F(2) * F(1) * F(1) != F(1)
          and F(3) == F(1) * F(1) + 2 * F(1) * F(1))
    check("counterexample without hdAP arithmetic", F(1) - 2 * F(0) * F(0) * F(0) != F(0))
    check("counterexample coefficient three arithmetic", F(4) == F(1) + 3 * F(1)
          and F(4) - 2 * F(1) * F(1) * F(1) != F(1))

    # ---------- static page and deterministic regeneration ----------
    page_text = page_path.read_text(encoding="utf-8")
    check("page has no unresolved markers", "@@" not in page_text and "<.olean>" not in page_text)
    check("page native shell", page_text.count('class="site-nav"') == 1
          and page_text.count('<footer class="footer">') == 1
          and page_text.count('class="breadcrumbs small"') == 1
          and 'data-portal-shell=' in page_text)
    check("page breadcrumb metadata", "Riemann &amp; Zahlentheorie" in page_text
          and "EnergyReduction.lean" in page_text and '<span aria-current="page">energy_reduction</span>' in page_text)
    check("page individual identity", "<h1><code>energy_reduction</code></h1>" in page_text
          and UNIT in page_text and SOURCE_SHA in page_text)
    check("page exact theorem and type", html.escape(theorem_source) in page_text
          and html.escape(rec["elaboratedType"]) in page_text)
    check("page honest analytic scope", "Beide sind Voraussetzungen, keine auf dieser Seite hergeleiteten Ableitungssätze" in page_text
          and "Kein Nanoda-Replay" in page_text and "keine externe Drittprüfung" in page_text)
    check("page no RH/M1/SSZ completion claim", "Aus diesem Lemma folgt weder RH noch ein M1/T09- oder SSZ-Ergebnis" in page_text
          and "Andere Kopien-IDs bleiben separate offene Kurationsverpflichtungen" in page_text)
    check("page full dependency lists", "typeDeps (18 Einträge, vollständig)" in page_text
          and "proofDeps (127 Einträge, vollständig)" in page_text)
    check("page displays evidence hashes", EVIDENCE_SHA in page_text and HISTORY_SHA in page_text
          and RUN_SHA in page_text and CONTROL_SHA in page_text and OLEAN_SHA in page_text)
    check("page three individual steps", page_text.count('class="step active energy-step"') == 1
          and page_text.count('class="step energy-step"') == 2)
    check("page bilingual documentation", "9. English documentation (mathematically equivalent)" in page_text
          and "Complete derivation" in page_text and "Interactive laboratory and player" in page_text)
    check("page unambiguous rational fixture delimiter", "1/2; -4; 13; -2; 5/4; 8; -3/4" in page_text
          and "1/2/-4/13/-2/5/4/8/-3/4" not in page_text)
    check("page preliminary pin limit explicit", "recordEqualsPin:false" in page_text
          and "versionedKernelPin:null" in page_text and "beide offiziellen Läufe" in page_text)
    check("page no private paths", not any(token in page_text for token in ("/home/", "/root/", "/tmp/")))
    before = sha(page_path)
    built = subprocess.run([sys.executable, "-B", "scripts/build_rh_energy_reduction_page.py"], cwd=ROOT,
                           env={**os.environ, "BEWEISE_REPO": str(repo)}, capture_output=True, text=True, timeout=120)
    check("builder exits zero", built.returncode == 0, (built.stdout + built.stderr)[-500:])
    check("builder regenerates byte-identical page", sha(page_path) == before, (built.stdout + built.stderr)[-500:])
    report["pageSha256"] = sha(page_path)
    check("QA script revision and self-hash recorded", report["qaRevision"] == QA_REVISION
          and report["qaScriptSha256"] == sha(Path(__file__).resolve()))
    check("QA builder hash recorded", report["builderSha256"] == sha(ROOT / "scripts/build_rh_energy_reduction_page.py"))

    # Fetch actual page and all central evidence through the selected base.
    fetch_rels = [PAGE_REL, PIN_REL, f"{EV_REL}/source-record.json", f"{EV_REL}/history-verification.json",
                  f"{EV_REL}/reproduction-inputs.json", f"{EV_REL}/finalize-attempt-01.json",
                  f"{EV_REL}/negative-controls/Counterexamples.lean"]
    for run in ("run1", "run2"):
        fetch_rels.extend([f"{EV_REL}/{run}/reproduction.json",
                           f"{EV_REL}/negative-controls/{run}/reproduction.json"])
    for rel in fetch_rels:
        status, body = fetch(base, rel)
        check(f"http 200 {rel}", status == 200, status)
        if status == 200:
            check(f"served bytes {rel}", hashlib.sha256(body).hexdigest() == sha(ROOT / rel))

    # ---------- real browser interactions ----------
    with sync_playwright() as p:
        browser = p.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
                                    headless=True, args=["--no-sandbox"])
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        page.on("console", lambda m: report["consoleErrors"].append(m.text) if m.type == "error" else None)
        page.on("pageerror", lambda e: report["pageErrors"].append(str(e)))
        page.on("response", lambda r: report["responseErrors"].append(f"{r.status} {r.url}") if r.status >= 400 else None)
        response = page.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        check("browser page HTTP 200", response is not None and response.status == 200, response.status if response else None)
        check("browser title and declaration", "energy_reduction" in page.title()
              and page.locator("#theorem-detail h1 code").inner_text() == "energy_reduction")
        check("browser complete native shell", page.locator(".site-nav").count() == 1
              and page.locator("footer.footer").count() == 1 and page.locator(".breadcrumbs").count() == 1
              and page.locator(".nav-links a[aria-current='page']").count() == 1)
        check("browser breadcrumb trail", all(token in page.inner_text(".breadcrumbs") for token in
              ("Overview", "Proofs", "Riemann", "EnergyReduction.lean", "energy_reduction")))
        check("browser MathJax rendered", page.locator("mjx-container").count() >= 10, page.locator("mjx-container").count())
        check("browser three individual steps", page.locator(".energy-step").count() == 3
              and page.locator(".energy-step.active").count() == 1)
        check("browser initial product and derivative", page.inner_text("#energy-product") == "6"
              and page.inner_text("#energy-derivative") == "167")
        check("browser initial cancellation terms", page.inner_text("#energy-cancel-h") == "132"
              and page.inner_text("#energy-cancel-ap") == "132" and page.inner_text("#energy-cancel-difference") == "0")
        check("browser initial conclusion", page.inner_text("#energy-lhs") == "35" and page.inner_text("#energy-rhs") == "35"
              and page.inner_text("#energy-residual") == "0")
        check("browser initial hypotheses", page.inner_text("#energy-hprod").startswith("numerisch erfüllt")
              and page.inner_text("#energy-hdap").startswith("numerisch erfüllt")
              and page.inner_text("#energy-applicability").startswith("Beide Hypothesen"))
        check("browser initial calc status", all(token in page.inner_text("#energy-calc") for token in
              ("hprod=true", "hdAP=true", "Theorem numerisch anwendbar=true", "Residuum numerisch null=true")))
        initial_curve = page.get_attribute("#energy-residual-line", "d") or ""
        check("browser initial SVG residual line", len(initial_curve) > 20 and page.get_attribute("#energy-current-point", "r") == "7")
        check("browser initial cancellation bars", float(page.get_attribute("#energy-bar-h", "width")) == 450
              and float(page.get_attribute("#energy-bar-ap", "width")) == 450)

        expected = {
            "standard": ("6", "167", "132", "132", "35", "35", "0", True),
            "negative": ("-6", "-167", "-132", "-132", "-35", "-35", "0", True),
            "zero": ("0", "0", "0", "0", "0", "0", "0", True),
            "fraction": ("-2", "13", "3", "3", "10", "10", "0", True),
            "brokenProduct": ("6", "145", "110", "132", "13", "35", "-22", False),
            "brokenDerivative": ("6", "167", "132", "132", "34", "35", "-1", False),
            "alteredCoefficient": ("1", "3", "2", "2", "2", "1", "1", False),
        }
        ids = ("#energy-product", "#energy-derivative", "#energy-cancel-h", "#energy-cancel-ap",
               "#energy-lhs", "#energy-rhs", "#energy-residual")
        for name, values in expected.items():
            page.click(f'[data-energy-preset="{name}"]')
            for selector, value in zip(ids, values[:7]):
                check(f"preset {name} {selector}", page.inner_text(selector) == value,
                      (page.inner_text(selector), value))
            applicability = page.inner_text("#energy-applicability")
            check(f"preset {name} applicability", applicability.startswith("Beide Hypothesen") if values[7]
                  else applicability.startswith("Mindestens eine"), applicability)
            conclusion = page.inner_text("#energy-conclusion")
            if values[7]:
                check(f"preset {name} conclusion", "numerisch bestätigt" in conclusion, conclusion)
            else:
                check(f"preset {name} no original conclusion", "Keine Original-Theoremkonklusion anwendbar" in conclusion
                      and "Kein Original-Gegenbeispiel" in page.inner_text("#energy-calc"), conclusion)
        page.click('[data-energy-preset="invalid"]')
        check("invalid input has no fabricated curve", (page.get_attribute("#energy-residual-line", "d") or "") == ""
              and page.get_attribute("#energy-current-point", "r") == "0"
              and page.inner_text("#energy-residual") == "NaN"
              and page.inner_text("#energy-applicability").startswith("Mindestens eine"))

        page.click('[data-energy-preset="standard"]')
        old_plot_label = page.locator("#energy-plot-label").text_content()
        page.locator("#energy-a").fill("4")
        page.locator("#energy-a").dispatch_event("input")
        check("free A input recomputes mathematics", page.inner_text("#energy-product") == "12"
              and page.inner_text("#energy-cancel-ap") == "264" and page.inner_text("#energy-lhs") == "-97"
              and page.inner_text("#energy-residual") == "-132"
              and page.inner_text("#energy-hprod").startswith("verletzt"))
        check("free A input updates SVG readouts", page.locator("#energy-plot-label").text_content() != old_plot_label
              and "-132" in (page.locator("#energy-plot-label").text_content() or ""),
              page.locator("#energy-plot-label").text_content())
        page.click('[data-energy-preset="standard"]')
        page.locator("#energy-phi").fill("12")
        page.locator("#energy-phi").dispatch_event("input")
        check("phi number synchronizes slider", page.locator("#energy-phi-slider").input_value() == "12"
              and page.inner_text("#energy-hdap").startswith("verletzt") and page.inner_text("#energy-residual") == "-12")
        page.locator("#energy-phi-slider").evaluate("el => { el.value = '11'; el.dispatchEvent(new Event('input', {bubbles:true})); }")
        check("phi slider synchronizes number and restores hypotheses", page.locator("#energy-phi").input_value() == "11"
              and page.inner_text("#energy-applicability").startswith("Beide Hypothesen"))
        page.locator("#energy-phi").fill("30")
        page.locator("#energy-phi").dispatch_event("input")
        check("phi outside initial slider range stays synchronized", page.locator("#energy-phi-slider").input_value() == "30"
              and float(page.locator("#energy-phi-slider").get_attribute("max")) >= 30)
        page.click('[data-energy-preset="standard"]')

        check("player initial", page.inner_text("#energy-step-count") == "Schritt 1/3")
        page.click("#energy-next")
        check("player next and lab synchronization", page.inner_text("#energy-step-count") == "Schritt 2/3"
              and page.inner_text("#step-formula").startswith("Schritt 2")
              and page.locator("#lab-panel").get_attribute("data-active-step") == "1"
              and page.get_attribute("#energy-bar-h", "opacity") == "1")
        page.click("#energy-prev")
        check("player previous", page.inner_text("#energy-step-count") == "Schritt 1/3")
        page.click('[data-energy-step="2"]')
        check("player direct selection", page.inner_text("#energy-step-count") == "Schritt 3/3"
              and page.locator("#energy-timeline").input_value() == "2"
              and page.get_attribute("#energy-zero-line", "stroke-width") == "6"
              and page.get_attribute("#energy-current-point", "r") == "11")
        page.locator("#energy-timeline").evaluate("el => { el.value = '0'; el.dispatchEvent(new Event('input', {bubbles:true})); }")
        check("player timeline", page.inner_text("#energy-step-count") == "Schritt 1/3")
        page.locator("#proof-player").focus()
        page.keyboard.press("ArrowRight")
        check("player keyboard next", page.inner_text("#energy-step-count") == "Schritt 2/3")
        page.keyboard.press("ArrowLeft")
        check("player keyboard previous", page.inner_text("#energy-step-count") == "Schritt 1/3")
        page.locator("#energy-speed").evaluate("el => { el.value = '500'; el.dispatchEvent(new Event('input', {bubbles:true})); }")
        page.click("#energy-play")
        page.wait_for_timeout(650)
        page.click("#energy-pause")
        stopped_count = page.inner_text("#energy-step-count")
        page.wait_for_timeout(650)
        check("player auto and pause", stopped_count == "Schritt 2/3"
              and page.inner_text("#energy-step-count") == stopped_count, stopped_count)
        page.click("#energy-restart")
        check("player restart", page.inner_text("#energy-step-count") == "Schritt 1/3")
        page.click("#energy-play")
        page.wait_for_timeout(1700)
        check("player automatic completion", page.inner_text("#energy-step-count") == "Schritt 3/3"
              and page.inner_text("#energy-play") == "Automatisch ▶")
        page.click("#energy-restart")
        page.click("#energy-fullscreen")
        check("player fullscreen enters", page.evaluate("document.fullscreenElement !== null"))
        page.click("#energy-fullscreen")
        check("player fullscreen exits", page.evaluate("document.fullscreenElement === null"))
        check("player final visualization synchronization", page.locator("#lab-panel").get_attribute("data-active-step") == "0"
              and "Schritt 1" in page.inner_text("#step-formula"))

        old_theme = page.evaluate("document.documentElement.dataset.theme || ''")
        page.locator("[data-theme-toggle]").first.click()
        new_theme = page.evaluate("document.documentElement.dataset.theme || ''")
        check("theme toggle changes root theme", new_theme != old_theme, (old_theme, new_theme))
        page.locator("[data-theme-toggle]").first.click()

        # Check every same-origin HTML/data link, not just the page status.
        hrefs = page.locator("a[href]").evaluate_all("els => els.map(e => e.getAttribute('href'))")
        base_parts = urllib.parse.urlsplit(base)
        checked_links = 0
        for href in hrefs:
            if not href or href.startswith(("#", "mailto:", "javascript:")):
                continue
            absolute = urllib.parse.urljoin(f"{base}/{PAGE_REL}", href)
            parts = urllib.parse.urlsplit(absolute)
            if parts.netloc != base_parts.netloc:
                continue
            rel = parts.path.lstrip("/")
            if base_parts.path and not rel.startswith(base_parts.path.lstrip("/")):
                continue
            if base_parts.path:
                rel = rel[len(base_parts.path.lstrip("/")):].lstrip("/")
            if not rel or rel.endswith("/"):
                continue
            status, _ = fetch(base, rel)
            checked_links += 1
            check(f"link {rel}", status == 200, status)
        check("same-origin links exercised", checked_links >= 15, checked_links)
        page.screenshot(path=str(out / "desktop.png"), full_page=True)
        report["screenshots"].append("desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True)
        mobile.on("console", lambda m: report["consoleErrors"].append("mobile: " + m.text) if m.type == "error" else None)
        mobile.on("pageerror", lambda e: report["pageErrors"].append("mobile: " + str(e)))
        mobile.on("response", lambda r: report["responseErrors"].append(f"mobile {r.status} {r.url}") if r.status >= 400 else None)
        mobile.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        check("mobile page and declaration", mobile.locator("#theorem-detail h1 code").inner_text() == "energy_reduction")
        check("mobile no horizontal overflow", mobile.evaluate("document.documentElement.scrollWidth <= window.innerWidth + 1"),
              mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:window.innerWidth})"))
        check("mobile controls and player present", mobile.locator("#energy-a").count() == 1
              and mobile.locator("#energy-next").count() == 1 and mobile.locator(".site-nav").count() == 1)
        menu = mobile.locator(".menu-toggle").first
        old_expanded = menu.get_attribute("aria-expanded")
        menu.click()
        check("mobile navigation toggles", menu.get_attribute("aria-expanded") != old_expanded)
        mobile.click('[data-energy-preset="negative"]')
        check("mobile interaction recomputes", mobile.inner_text("#energy-lhs") == "-35"
              and mobile.inner_text("#energy-residual") == "0")
        mobile.click("#energy-next")
        check("mobile player interaction", mobile.inner_text("#energy-step-count") == "Schritt 2/3")
        mobile.screenshot(path=str(out / "mobile.png"), full_page=True)
        report["screenshots"].append("mobile.png")
        browser.close()

    check("no console errors", not report["consoleErrors"], report["consoleErrors"][:3])
    check("no page errors", not report["pageErrors"], report["pageErrors"][:3])
    check("no response errors", not report["responseErrors"], report["responseErrors"][:3])
    report["passed"] = sum(1 for item in report["checks"] if item["ok"])
    report["total"] = len(report["checks"])
    report["ok"] = all(item["ok"] for item in report["checks"])
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"QA {'OK' if report['ok'] else 'FAILED'} {report['passed']}/{report['total']} report={out / 'report.json'}")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
