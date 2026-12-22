#!/usr/bin/env python3
"""Artifact and Chromium QA for weighted_split-59b5a4963b.

Usage: python3 -B scripts/qa_rh_weighted_split_page.py BASE_URL OUT_DIR [local|pre|post]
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
UNIT = "weighted_split-59b5a4963b"
PAGE_REL = "proofs/rh-weighted-split.html"
SOURCE_REL = "eigen/riemann/lean-bridge/EnergyReduction.lean"
SOURCE_SHA = "eda102a09c30872785cfb20bf5484b6c8aee7e8f573d0276a31a4f62057a9333"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
PIN_REL = "data/proof-atlas/kernel-exports/weighted_split.jsonl"
PIN_SHA = "2a00d65cb3c2d9090e53eeafec8ad67c4e77aa76a964bafc5f0efd2c35466f81"
EV_REL = "data/proof-atlas/evidence/weighted_split_59b5a4963b_0bf3722"
EVIDENCE_SHA = "7578105540ffc81dd79be0a5cdacaa200ef971ce5325dde81f4619e08676e23c"
HISTORY_SHA = "461b9dff523ca41261991c6608e5b728ea51b41b3e18599c99f95105887c5961"
RUN_SHA = "c6f9a402a556996243a276e962c4af298e5319a148dc0091677e7a94cb238478"
CONTROL_SHA = "3ab976cd71340efbef34146187d473eff49b78327052c4d33f0c5e8ecebe4331"
BLOCK_SHA = "bc38d49f6a7062789d1951bd2136e02465aff973d4b1fb6764e634c9f5cd11bc"
OLEAN_SHA = "28e23428465b9cb83eec6838008745a370a9e4bd7d9e10001058d6eae4a55ec2"
QA_REVISION = "weighted-split-qa-r1-nonfinite-and-full-player"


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


def calculate(args: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    s, wp, w = args
    a = s * wp ** 2
    b = 2 * w ** 2
    return a, b, a + b, a - b


def main() -> int:
    if len(sys.argv) < 3:
        print("usage: qa_rh_weighted_split_page.py BASE_URL OUT_DIR [local|pre|post]", file=sys.stderr)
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
        "builderSha256": sha(ROOT / "scripts/build_rh_weighted_split_page.py"),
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
    theorem_bytes = b"".join(source_bytes.splitlines(keepends=True)[33:38])
    check("theorem block bytes", len(theorem_bytes) == 271, len(theorem_bytes))
    check("theorem block sha256", hashlib.sha256(theorem_bytes).hexdigest() == BLOCK_SHA)
    theorem_source = theorem_bytes.decode("utf-8")
    check("theorem source exact heading", theorem_source.startswith("theorem weighted_split {SΦ w' w : ℝ}"))
    check("theorem source exact tactics", all(token in theorem_source for token in
          ("have h1", "have h2", "positivity", "refine ⟨?_, ?_⟩", "<;> linarith")))

    pin_path = ROOT / PIN_REL
    check("pin sha256", sha(pin_path) == PIN_SHA)
    pin_lines = pin_path.read_text(encoding="utf-8").splitlines()
    check("pin markers", pin_lines[0] == "KERNEL_EXPORT_BEGIN" and pin_lines[-1] == "KERNEL_EXPORT_END 1")
    records = [json.loads(line) for line in pin_lines if line.startswith("{")]
    check("pin exactly one record", len(records) == 1)
    rec = records[0]
    check("pin declaration identity", rec["name"] == "weighted_split" and rec["module"] == "EnergyReduction"
          and rec["kind"] == "theorem" and not rec["isPrivate"] and not rec["isInternal"])
    check("pin dependency counts", len(rec["typeDeps"]) == 25 and len(rec["proofDeps"]) == 150,
          (len(rec["typeDeps"]), len(rec["proofDeps"])))
    check("pin axiom whitelist", rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"])
    check("pin no sorryAx", "sorryAx" not in rec["axioms"])
    for dep in ("mul_nonneg", "Even.pow_nonneg", "And.intro",
                "Mathlib.Tactic.Linarith.eq_of_not_lt_of_not_gt", "sub_eq_zero_of_eq"):
        check(f"required proofDep {dep}", dep in rec["proofDeps"])
    for dep in ("weighted_split", "energy_reduction", "RiemannHypothesis", "Real.exp", "Real.log", "deriv"):
        check(f"forbidden proofDep {dep}", dep not in rec["proofDeps"])

    ev = ROOT / EV_REL
    inputs = json.loads((ev / "reproduction-inputs.json").read_text(encoding="utf-8"))
    check("fixed inputs frozen before official runs", inputs["officialStatus"] == "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2")
    check("exact elaborated type frozen", rec["elaboratedType"] == inputs["acceptance"]["elaboratedTypeExact"])
    check("evidence summary sha256", sha(ev / "source-record.json") == EVIDENCE_SHA)
    check("history summary sha256", sha(ev / "history-verification.json") == HISTORY_SHA)
    evidence = json.loads((ev / "source-record.json").read_text(encoding="utf-8"))
    history = json.loads((ev / "history-verification.json").read_text(encoding="utf-8"))
    check("evidence status and deep equality", evidence["evidenceStatus"] == "FRESH_TWO_OFFICIAL_LEAN_COMPILES_KERNEL_EXPORT_AND_AXIOM_PROBES_PLUS_TWO_CONTROL_RUNS"
          and evidence["recordsDeepEqual"] is True)
    check("three failed attempts preserved", len(evidence.get("failedAttempts", [])) == 3)
    check("control revision two", evidence["negativeControls"].get("controlRevision") == 2)
    check("technical summary failure preserved", (ev / "finalize-attempt-01.json").is_file())

    run_reports = []
    for run in ("run1", "run2"):
        reproduction_path = ev / run / "reproduction.json"
        check(f"{run} report sha256", sha(reproduction_path) == RUN_SHA)
        reproduction = json.loads(reproduction_path.read_text(encoding="utf-8"))
        run_reports.append(reproduction)
        check(f"{run} ok and pin equality", reproduction.get("ok") is True
              and reproduction.get("recordEqualsPin") is True and reproduction.get("noSorryAx") is True)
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
        check(f"{run} three altered-statement counterexamples", control.get("counterexamples") ==
              ["control_hS_necessary", "control_hcoef_necessary", "control_coefficient_two_necessary"])
        check(f"{run} contamination detected and rejected", control["contamination"]["detected"] is True
              and control["contamination"]["whitelistRejected"] is True)
        check(f"{run} sorry rejected", control["sorryControl"]["strictCompileRejected"] is True
              and control["sorryControl"]["oleanProduced"] is False)
        check(f"{run} reversed-hS proof rejected", control["brokenTarget"]["strictCompileRejected"] is True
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
    check("discarded coefficient control preserved", (ev / "negative-controls" / "failed-run1-coefficient-mutation-still-compiles").is_dir())

    check("history block binding", history.get("theoremBlockSha256") == BLOCK_SHA and history.get("theoremBlockBytes") == 271)
    check("history three snapshots", len(history.get("results", [])) == 3)
    for result in history.get("results", []):
        snapshot = ROOT / result["snapshot"]["path"]
        data = snapshot.read_bytes()
        check(f"history snapshot {result['commit'][:7]}", sha(snapshot) == result["snapshot"]["sha256"] == SOURCE_SHA
              and b"".join(data.splitlines(keepends=True)[33:38]) == theorem_bytes)

    # ---------- independent exact-rational implementation checks ----------
    fixtures = {
        "zeroS": ((F := Fraction)(0), F(3), F(0)),
        "positiveS": (F(2), F(0), F(0)),
        "rational": (F(1, 2), F(0), F(0)),
        "negativeS": (F(-2), F(1), F(1)),
        "brokenSum": (F(1), F(1), F(0)),
        "altered": (F(2), F(1), F(1)),
    }
    expected = {
        "zeroS": (F(0), F(0), F(0), F(0)), "positiveS": (F(0), F(0), F(0), F(0)),
        "rational": (F(0), F(0), F(0), F(0)), "negativeS": (F(-2), F(2), F(0), F(-4)),
        "brokenSum": (F(1), F(0), F(1), F(1)), "altered": (F(2), F(2), F(4), F(0)),
    }
    for name, args in fixtures.items():
        actual = calculate(args)
        check(f"exact rational fixture {name}", actual == expected[name], actual)
    check("counterexample without hS arithmetic", calculate(fixtures["negativeS"])[2] == 0
          and calculate(fixtures["negativeS"])[0] == -2)
    check("counterexample without hcoef arithmetic", calculate(fixtures["brokenSum"])[0] == 1
          and calculate(fixtures["brokenSum"])[2] == 1)
    check("altered coefficient arithmetic", calculate(fixtures["altered"])[3] == 0
          and calculate(fixtures["altered"])[0] == 2 and calculate(fixtures["altered"])[1] == 2)

    # ---------- static page and byte-identical regeneration ----------
    page_text = page_path.read_text(encoding="utf-8")
    check("page has no unresolved markers", "@@" not in page_text and "<.olean>" not in page_text)
    check("page native shell", page_text.count('class="site-nav"') == 1
          and page_text.count('<footer class="footer">') == 1 and page_text.count('class="breadcrumbs small"') == 1)
    check("page breadcrumb metadata", "Riemann &amp; Zahlentheorie" in page_text
          and "EnergyReduction.lean" in page_text and 'aria-current="page">weighted_split</span>' in page_text)
    check("page individual identity", "<h1><code>weighted_split</code></h1>" in page_text and UNIT in page_text)
    check("page exact theorem and type", html.escape(theorem_source) in page_text
          and html.escape(rec["elaboratedType"]) in page_text)
    check("page honest hypothesis scope", "Beide Hypothesen bleiben Voraussetzungen" in page_text)
    check("page w-zero limit explicit", "Nicht direkt konkludiert wird \\(w=0\\)" in page_text)
    check("page no RH/M1/SSZ completion claim", "Aus diesem Lemma folgt weder RH noch ein M1/T09- oder SSZ-Ergebnis" in page_text)
    check("page full dependency lists", all(html.escape(dep) in page_text for dep in rec["typeDeps"] + rec["proofDeps"]))
    check("page displays evidence hashes", EVIDENCE_SHA in page_text and HISTORY_SHA in page_text
          and RUN_SHA in page_text and CONTROL_SHA in page_text)
    check("page four individual steps", page_text.count('class="ws-step"') == 4)
    check("page bilingual documentation", 'lang="en" id="english"' in page_text
          and "Complete English mathematical version" in page_text and "Complete derivation" in page_text)
    check("page nonfinite handling explicit", "raw===''?NaN:Number(raw)" in page_text)
    check("page other copy IDs open", "weighted_split-4b551a5d14" in page_text and "weighted_split-6376931dc0" in page_text)
    check("page no private paths", not any(token in page_text for token in ("/home/", "/root/", "/tmp/")))
    before = sha(page_path)
    built = subprocess.run([sys.executable, "-B", "scripts/build_rh_weighted_split_page.py"], cwd=ROOT,
                           text=True, capture_output=True, check=False)
    check("builder exits zero", built.returncode == 0, (built.stdout + built.stderr)[-500:])
    check("builder regenerates byte-identical page", sha(page_path) == before, (built.stdout + built.stderr)[-500:])
    check("QA script revision and self-hash recorded", report["qaRevision"] == QA_REVISION
          and report["qaScriptSha256"] == sha(Path(__file__).resolve()))
    check("QA builder hash recorded", report["builderSha256"] == sha(ROOT / "scripts/build_rh_weighted_split_page.py"))

    served = [PAGE_REL, PIN_REL, f"{EV_REL}/source-record.json", f"{EV_REL}/history-verification.json",
              f"{EV_REL}/reproduction-inputs.json", f"{EV_REL}/run1/reproduction.json",
              f"{EV_REL}/run2/reproduction.json", f"{EV_REL}/negative-controls/run1/reproduction.json",
              f"{EV_REL}/negative-controls/run2/reproduction.json"]
    for rel in served:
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
        check("browser title and declaration", "weighted_split" in page.title()
              and page.locator("#theorem-detail h1 code").inner_text() == "weighted_split")
        check("browser complete native shell", page.locator(".site-nav").count() == 1
              and page.locator("footer.footer").count() == 1 and page.locator(".breadcrumbs").count() == 1
              and page.locator(".nav-links a[aria-current='page']").inner_text() == "Proofs")
        check("browser breadcrumb trail", all(token in page.inner_text(".breadcrumbs") for token in
              ("Overview", "Proofs", "Riemann & Zahlentheorie", "EnergyReduction.lean", "weighted_split")))
        check("browser MathJax rendered", page.locator("mjx-container").count() >= 10, page.locator("mjx-container").count())
        check("browser four individual steps", page.locator(".ws-step").count() == 4
              and page.locator(".ws-step.active").count() == 1)
        check("browser initial values", page.inner_text("#ws-a") == "0" and page.inner_text("#ws-b") == "0"
              and page.inner_text("#ws-sum") == "0" and page.inner_text("#ws-altered") == "0")
        check("browser initial applicable", "BEIDE HYPOTHESEN" in page.inner_text("#ws-applicability")
              and "A=0 UND B=0" in page.inner_text("#ws-conclusion"))

        preset_expectations = {
            "zeroS": ("0", "0", "0", "0", True), "positiveS": ("0", "0", "0", "0", True),
            "negativeS": ("-2", "2", "0", "-4", False), "brokenSum": ("1", "0", "1", "1", False),
            "altered": ("2", "2", "4", "0", False),
        }
        for name, (a, b, total, altered, applicable) in preset_expectations.items():
            page.locator(f'[data-ws-preset="{name}"]').click()
            check(f"preset {name} values", (page.inner_text("#ws-a"), page.inner_text("#ws-b"),
                  page.inner_text("#ws-sum"), page.inner_text("#ws-altered")) == (a, b, total, altered))
            check(f"preset {name} applicability", ("BEIDE HYPOTHESEN" in page.inner_text("#ws-applicability")) == applicable,
                  page.inner_text("#ws-applicability"))
            if not applicable:
                check(f"preset {name} no original conclusion", "KEINE ORIGINAL-KONKLUSION" in page.inner_text("#ws-conclusion"))
        page.locator('[data-ws-preset="negativeS"]').click()
        check("negative preset SVG bars", float(page.get_attribute("#ws-bar-a", "width")) == 250
              and float(page.get_attribute("#ws-bar-b", "width")) == 250
              and float(page.get_attribute("#ws-bar-a", "x")) == 70)
        page.locator('[data-ws-preset="invalid"]').click()
        check("invalid input marked nonfinite", "NICHT ENDLICH" in page.inner_text("#ws-applicability")
              and page.inner_text("#ws-a") == "NaN")
        check("invalid input has no fabricated bars", page.get_attribute("#ws-bar-a", "width") == "0"
              and page.get_attribute("#ws-bar-b", "width") == "0")
        page.locator("#ws-s").fill("")
        page.locator("#ws-s").dispatch_event("input")
        check("empty input is not coerced to zero", "NICHT ENDLICH" in page.inner_text("#ws-applicability"))

        page.locator('[data-ws-preset="brokenSum"]').click()
        page.locator("#ws-wp").fill("2")
        page.locator("#ws-wp").dispatch_event("input")
        check("free input recomputes mathematics", page.inner_text("#ws-a") == "4"
              and page.inner_text("#ws-sum") == "4" and page.inner_text("#ws-altered") == "4")
        check("number input synchronizes slider", page.locator("#ws-wp-slider").input_value() == "2")
        page.locator("#ws-wp-slider").evaluate("el => { el.value = '3'; el.dispatchEvent(new Event('input', {bubbles:true})); }")
        check("slider synchronizes number and values", page.locator("#ws-wp").input_value() == "3"
              and page.inner_text("#ws-a") == "9" and page.inner_text("#ws-sum") == "9")

        check("player initial", page.inner_text("#ws-step-count") == "Schritt 1/4")
        page.locator("#ws-next").click()
        check("player next and lab synchronization", page.inner_text("#ws-step-count") == "Schritt 2/4"
              and page.locator("#lab-panel").get_attribute("data-active-step") == "1"
              and "2 * w ^ 2" in page.inner_text("#step-lean"))
        page.locator("#ws-prev").click()
        check("player previous", page.inner_text("#ws-step-count") == "Schritt 1/4")
        page.locator('[data-ws-step="3"]').click()
        check("player direct selection", page.inner_text("#ws-step-count") == "Schritt 4/4"
              and page.locator("#ws-timeline").input_value() == "3" and "linarith" in page.inner_text("#step-lean"))
        page.locator("#ws-timeline").evaluate("el => { el.value = '1'; el.dispatchEvent(new Event('input', {bubbles:true})); }")
        check("player timeline", page.inner_text("#ws-step-count") == "Schritt 2/4")
        page.locator("#proof-player").focus()
        page.keyboard.press("ArrowRight")
        check("player keyboard next", page.inner_text("#ws-step-count") == "Schritt 3/4")
        page.keyboard.press("ArrowLeft")
        check("player keyboard previous", page.inner_text("#ws-step-count") == "Schritt 2/4")
        page.keyboard.press("r")
        check("player keyboard restart", page.inner_text("#ws-step-count") == "Schritt 1/4")
        page.locator("#ws-speed").fill("250")
        page.locator("#ws-play").click()
        page.wait_for_function("document.getElementById('ws-step-count').textContent === 'Schritt 2/4'", timeout=4000)
        page.locator("#ws-pause").click()
        stopped = page.inner_text("#ws-step-count")
        page.wait_for_timeout(400)
        check("player auto and pause", stopped == "Schritt 2/4" and page.inner_text("#ws-step-count") == stopped)
        page.locator("#ws-restart").click()
        check("player restart", page.inner_text("#ws-step-count") == "Schritt 1/4")
        page.locator("#ws-play").click()
        page.wait_for_function("document.getElementById('ws-step-count').textContent === 'Schritt 4/4'", timeout=5000)
        check("player automatic completion", page.inner_text("#ws-step-count") == "Schritt 4/4")
        page.locator("#ws-fullscreen").click()
        page.wait_for_timeout(150)
        check("player fullscreen enters", page.evaluate("document.fullscreenElement !== null"))
        page.locator("#ws-fullscreen").click()
        page.wait_for_timeout(150)
        check("player fullscreen exits", page.evaluate("document.fullscreenElement === null"))

        old_theme = page.evaluate("document.documentElement.getAttribute('data-theme')")
        page.locator("[data-theme-toggle]").first.click()
        new_theme = page.evaluate("document.documentElement.getAttribute('data-theme')")
        check("theme toggle changes root theme", new_theme != old_theme, (old_theme, new_theme))
        page.locator("[data-theme-toggle]").first.click()
        page.screenshot(path=str(out / "desktop.png"), full_page=True)
        report["screenshots"].append("desktop.png")

        hrefs = page.locator("a[href]").evaluate_all("els => els.map(e => e.getAttribute('href'))")
        checked_links = 0
        for href in hrefs:
            if not href or href.startswith(("mailto:", "javascript:")):
                continue
            absolute = urllib.parse.urljoin(page.url, href)
            split = urllib.parse.urlsplit(absolute)
            if split.scheme not in ("http", "https") or split.netloc != urllib.parse.urlsplit(base).netloc:
                continue
            rel = split.path.lstrip("/")
            if base.endswith("/ssz-research-portal") and rel.startswith("ssz-research-portal/"):
                rel = rel[len("ssz-research-portal/"):]
            status, _ = fetch(base, rel)
            check(f"link {rel}", status == 200, status)
            checked_links += 1
        check("same-origin links exercised", checked_links >= 10, checked_links)

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True)
        mobile.on("console", lambda m: report["consoleErrors"].append("mobile: " + m.text) if m.type == "error" else None)
        mobile.on("pageerror", lambda e: report["pageErrors"].append("mobile: " + str(e)))
        mobile.on("response", lambda r: report["responseErrors"].append(f"mobile {r.status} {r.url}") if r.status >= 400 else None)
        mobile.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        check("mobile page and declaration", mobile.locator("#theorem-detail h1 code").inner_text() == "weighted_split")
        check("mobile no horizontal overflow", mobile.evaluate("document.documentElement.scrollWidth <= window.innerWidth + 1"),
              (mobile.evaluate("document.documentElement.scrollWidth"), mobile.evaluate("window.innerWidth")))
        check("mobile controls and player present", mobile.locator("#ws-s").count() == 1
              and mobile.locator("#ws-next").count() == 1 and mobile.locator(".site-nav").count() == 1)
        menu = mobile.locator(".menu-toggle").first
        old_expanded = menu.get_attribute("aria-expanded")
        menu.click()
        check("mobile navigation toggles", menu.get_attribute("aria-expanded") != old_expanded)
        mobile.locator('[data-ws-preset="negativeS"]').click()
        check("mobile interaction recomputes", mobile.inner_text("#ws-a") == "-2"
              and mobile.inner_text("#ws-b") == "2" and mobile.inner_text("#ws-sum") == "0")
        mobile.locator("#ws-next").click()
        check("mobile player interaction", mobile.inner_text("#ws-step-count") == "Schritt 2/4")
        mobile.screenshot(path=str(out / "mobile.png"), full_page=True)
        report["screenshots"].append("mobile.png")
        browser.close()

    check("no console errors", not report["consoleErrors"], report["consoleErrors"][:3])
    check("no page errors", not report["pageErrors"], report["pageErrors"][:3])
    check("no response errors", not report["responseErrors"], report["responseErrors"][:3])
    report["passed"] = sum(1 for row in report["checks"] if row["ok"])
    report["total"] = len(report["checks"])
    report["ok"] = all(row["ok"] for row in report["checks"]) and not report["pageErrors"]
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"WEIGHTED_SPLIT QA {'OK' if report['ok'] else 'FAILED'} {report['passed']}/{report['total']} report={out / 'report.json'}")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
