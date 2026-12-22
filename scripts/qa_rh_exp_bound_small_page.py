#!/usr/bin/env python3
"""Independent artifact and Chromium QA for exp_bound_small-0fd7029226.

Usage: python3 -B scripts/qa_rh_exp_bound_small_page.py BASE_URL OUT_DIR [local|pre|post]
The script never treats numerical samples as a proof and never claims a new
Lean replay: the two existing EndpointBounds exports are checked as such.
"""
from __future__ import annotations

import hashlib
import html
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
UNIT = "exp_bound_small-0fd7029226"
PAGE_REL = "proofs/rh-exp-bound-small.html"
SOURCE_REL = "eigen/riemann/lean-bridge/EndpointBounds.lean"
SOURCE_SHA = "132b188d2643eacb21e025ed2cb0b453256f4257fc6483398126cf0e4c33a430"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
PIN_REL = "data/proof-atlas/kernel-exports/exp_bound_small.jsonl"
PIN_SHA = "4fde57ea4a1c2be6cc7c9b3d47cb4c21393732a5e552e6a2d72bda9cee38beac"
EV_REL = "data/proof-atlas/evidence/exp_bound_small_0fd7029226_0bf3722"
OLD_EV_REL = "data/proof-atlas/evidence/endpoint_c_positive_132b188d_0bf3722"
BLOCK_SHA = "1ceb5b7e8a2af7dda8fe56bea66366f4b7f4b99c84c1f6c5fbdbfd3ea5c7f007"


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


def calculate(c: float, beta: float, eps: float, r: float, m: float) -> dict[str, float]:
    threshold = math.log(c / eps) / (2 * beta)
    bound = c * math.exp(-(2 * beta * r))
    return {"threshold": threshold, "bound": bound, "r_residual": r - threshold,
            "bound_residual": bound - eps, "m_residual": abs(m) - eps}


def main() -> int:
    if len(sys.argv) < 3:
        print("usage: qa_rh_exp_bound_small_page.py BASE_URL OUT_DIR [local|pre|post]", file=sys.stderr)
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
        "checks": [], "consoleErrors": [], "pageErrors": [], "responseErrors": [],
        "screenshots": [], "ok": False,
    }

    def safe(detail: object) -> str:
        text = str(detail)
        return text.replace(str(ROOT), "<portal>").replace(str(ROOT.parent), "<private-root>")[:800]

    def check(name: str, condition: bool, detail: object = "") -> None:
        report["checks"].append({"name": name, "ok": bool(condition), "detail": safe(detail)})

    # ---------- fixed source and existing formal evidence ----------
    source_path = ROOT.parent / "beweise-repo" / SOURCE_REL
    source_bytes = source_path.read_bytes()
    source = source_bytes.decode("utf-8")
    check("source sha256", sha(source_path) == SOURCE_SHA)
    check("source commit pin", COMMIT == "0bf3722a4e9bb07344f3b615fa00cf148182b36c")
    theorem_bytes = b"".join(source_bytes.splitlines(keepends=True)[33:50])
    check("theorem block bytes", len(theorem_bytes) == 872, len(theorem_bytes))
    check("theorem block sha256", hashlib.sha256(theorem_bytes).hexdigest() == BLOCK_SHA)
    theorem_source = theorem_bytes.decode("utf-8")
    check("theorem source exact heading", theorem_source.startswith("theorem exp_bound_small {M C R β ε : ℝ}"))
    check("theorem source exact proof endpoints", "have hkey" in theorem_source and "_ = ε := by field_simp" in theorem_source)

    pin_path = ROOT / PIN_REL
    check("pin sha256", sha(pin_path) == PIN_SHA)
    pin_lines = pin_path.read_text(encoding="utf-8").splitlines()
    check("pin markers", pin_lines[0] == "KERNEL_EXPORT_BEGIN" and pin_lines[-1] == "KERNEL_EXPORT_END 1")
    records = [json.loads(line) for line in pin_lines if line.startswith("{")]
    check("pin exactly one record", len(records) == 1)
    rec = records[0]
    check("pin declaration identity", rec["name"] == "exp_bound_small" and rec["module"] == "EndpointBounds"
          and rec["kind"] == "theorem" and not rec["isPrivate"] and not rec["isInternal"])
    check("pin dependency counts", len(rec["typeDeps"]) == 28 and len(rec["proofDeps"]) == 236,
          (len(rec["typeDeps"]), len(rec["proofDeps"])))
    check("pin axiom whitelist", rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"])
    check("pin no sorryAx", "sorryAx" not in rec["axioms"])
    check("pin elaborated type", all(token in rec["elaboratedType"] for token in
          ("Real.log", "Real.exp", "Real.instLE.le", "abs M")))
    for dep in ("Real.exp_log", "Real.exp_le_exp", "Real.exp_pos", "div_le_iff₀",
                "one_div_le_one_div", "mul_le_mul_of_nonneg_left"):
        check(f"pin required proof dependency {dep}", dep in rec["proofDeps"])
    check("pin no self dependency", "exp_bound_small" not in rec["proofDeps"])
    check("pin no sister dependency", "endpoint_C_positive" not in rec["proofDeps"])

    ev = ROOT / EV_REL
    old_ev = ROOT / OLD_EV_REL
    evidence = json.loads((ev / "source-record.json").read_text(encoding="utf-8"))
    check("evidence record deep-equal flag", evidence.get("recordsDeepEqual") is True)
    check("evidence status is not new replay", evidence.get("evidenceStatus") == "existing-module-runs-record-extracted-not-a-new-kernel-replay")
    check("evidence pin binding", evidence["pin"]["sha256"] == PIN_SHA and evidence["pin"]["path"] == PIN_REL)
    check("evidence type binding", evidence["record"]["elaboratedType"] == rec["elaboratedType"])
    raw_records = []
    for run in ("run1", "run2"):
        raw_path = old_ev / run / "kernel-export.raw.log"
        report_path = old_ev / run / "reproduction.json"
        raw_lines = raw_path.read_text(encoding="utf-8").splitlines()
        found = [json.loads(line) for line in raw_lines if line.startswith("{")
                 and json.loads(line).get("name") == "exp_bound_small"]
        check(f"{run} exactly one target raw record", len(found) == 1)
        raw_records.extend(found)
        reproduction = json.loads(report_path.read_text(encoding="utf-8"))
        check(f"{run} existing module report ok", reproduction.get("ok") is True and reproduction.get("noSorryAx") is True)
        check(f"{run} original target explicitly endpoint", reproduction.get("targetRecord", {}).get("name") == "endpoint_C_positive")
        check(f"{run} source revision binding", reproduction.get("sourceSha256") == SOURCE_SHA
              and reproduction.get("sourceCommit") == COMMIT)
        for item in evidence["runs"]:
            if item["run"] == run:
                for key in ("rawLog", "reproduction", "compileLog", "axiomProbeLog"):
                    artifact = ROOT / item[key]["path"]
                    check(f"{run} {key} hash", artifact.is_file() and sha(artifact) == item[key]["sha256"])
    check("raw target records deep equal pin", len(raw_records) == 2 and raw_records[0] == raw_records[1] == rec)
    check("existing raw logs byte identical", (old_ev / "run1/kernel-export.raw.log").read_bytes()
          == (old_ev / "run2/kernel-export.raw.log").read_bytes())
    check("existing reproduction reports byte identical", (old_ev / "run1/reproduction.json").read_bytes()
          == (old_ev / "run2/reproduction.json").read_bytes())

    history = json.loads((ev / "history-verification.json").read_text(encoding="utf-8"))
    check("history block binding", history.get("theoremBlockSha256") == BLOCK_SHA
          and history.get("theoremBlockBytes") == 872)
    check("history three snapshots", len(history.get("results", [])) == 3)
    for result in history.get("results", []):
        snapshot = ROOT / result["snapshot"]["path"]
        data = snapshot.read_bytes()
        block = b"".join(data.splitlines(keepends=True)[33:50])
        check(f"history snapshot {result['commit'][:7]}", sha(snapshot) == result["snapshot"]["sha256"]
              and hashlib.sha256(block).hexdigest() == BLOCK_SHA and result["targetBlockByteIdentical"] is True)

    # ---------- independent numerical fixtures ----------
    standard = calculate(2, .5, .25, 2.1, .24)
    check("numeric standard threshold", math.isclose(standard["threshold"], 2.0794415416798357, rel_tol=0, abs_tol=1e-15), standard)
    check("numeric standard bound", math.isclose(standard["bound"], 0.2449128565059638, rel_tol=0, abs_tol=1e-15), standard)
    check("numeric standard hypotheses and conclusion", standard["r_residual"] >= 0 and abs(.24) <= standard["bound"] and abs(.24) <= .25)
    second = calculate(1, 1, .5, .35, .49)
    check("numeric second threshold", math.isclose(second["threshold"], 0.34657359027997264, rel_tol=0, abs_tol=1e-15))
    check("numeric second bound", math.isclose(second["bound"], 0.4965853037914095, rel_tol=0, abs_tol=1e-15))
    negative = calculate(.5, 2, 1, 0, .5)
    check("numeric negative threshold", math.isclose(negative["threshold"], -0.17328679513998632, rel_tol=0, abs_tol=1e-15)
          and negative["bound"] == .5)
    below = calculate(2, .5, .25, 1, .7)
    check("numeric below threshold is inapplicable", below["r_residual"] < 0 and below["bound"] > .25 and abs(.7) > .25)
    tight_r = math.log(8)
    tight = calculate(2, .5, .25, tight_r, .25)
    check("numeric threshold equality", tight["r_residual"] == 0 and abs(tight["bound_residual"]) < 1e-15, tight)
    try:
        import mpmath as mp
        mp.mp.dps = 60
        high_r = mp.log(mp.mpf(2) / mp.mpf("0.25")) / (2 * mp.mpf("0.5"))
        high_bound = mp.mpf(2) * mp.exp(-(2 * mp.mpf("0.5") * high_r))
        # The fixed reference has 30 significant digits; compare at exactly that
        # stated precision rather than demanding impossible infinite equality.
        check("numeric 60dps threshold", mp.nstr(high_r, 30) == "2.07944154167983592825169636437", mp.nstr(high_r, 55))
        check("numeric 60dps rounding residual", abs(high_bound - mp.mpf("0.25")) < mp.mpf("1e-55"), mp.nstr(high_bound - mp.mpf("0.25"), 12))
    except ImportError:
        check("numeric 60dps mpmath available", False, "mpmath unavailable")

    # ---------- static page and deterministic regeneration ----------
    page_text = page_path.read_text(encoding="utf-8")
    check("page has no unresolved markers", "@@" not in page_text)
    check("page native shell", page_text.count('class="site-nav"') == 1
          and page_text.count('<footer class="footer">') == 1
          and page_text.count('class="breadcrumbs small"') == 1
          and 'data-portal-shell=' in page_text)
    check("page individual identity", "<h1><code>exp_bound_small</code></h1>" in page_text
          and UNIT in page_text and SOURCE_SHA in page_text)
    check("page exact theorem and type", html.escape(theorem_source) in page_text
          and html.escape(rec["elaboratedType"]) in page_text)
    check("page honest evidence scope", "kein neuer Kernel-Replay" in page_text
          and "Keine Theorem-Konklusion anwendbar" in page_text
          and "keine" in page_text.lower() and "RH-Aussage" in page_text)
    check("page full dependency lists", "typeDeps (28 Einträge, vollständig)" in page_text
          and "proofDeps (236 Einträge, vollständig)" in page_text)
    check("page displays source-record hash", sha(ev / "source-record.json") in page_text)
    before = sha(page_path)
    built = subprocess.run([sys.executable, "-B", "scripts/build_rh_exp_bound_small_page.py"], cwd=ROOT,
                           env={**os.environ, "BEWEISE_REPO": str(ROOT.parent / "beweise-repo")},
                           capture_output=True, text=True, timeout=120)
    check("builder exits zero", built.returncode == 0, (built.stdout + built.stderr)[-500:])
    check("builder regenerates byte-identical page", sha(page_path) == before, (built.stdout + built.stderr)[-500:])
    report["pageSha256"] = sha(page_path)

    # Fetch the actual page and important local evidence through the selected base.
    for rel in (PAGE_REL, PIN_REL, f"{EV_REL}/source-record.json", f"{EV_REL}/history-verification.json"):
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
        check("browser title and declaration", "exp_bound_small" in page.title()
              and page.locator("#theorem-detail h1 code").inner_text() == "exp_bound_small")
        check("browser complete native shell", page.locator(".site-nav").count() == 1
              and page.locator("footer.footer").count() == 1 and page.locator(".breadcrumbs").count() == 1
              and page.locator(".nav-links a[aria-current='page']").count() == 1)
        check("browser MathJax rendered", page.locator("mjx-container").count() >= 5, page.locator("mjx-container").count())
        check("browser five individual steps", page.locator(".exp-step").count() == 5
              and page.locator(".exp-step.active").count() == 1)
        check("browser initial threshold", "2.07944154168" in page.inner_text("#exp-threshold"), page.inner_text("#exp-threshold"))
        check("browser initial bound", "0.244912856506" in page.inner_text("#exp-bound"), page.inner_text("#exp-bound"))
        check("browser initial hypotheses", all(token in page.inner_text("#exp-calc") for token in
              ("hC=true", "hβ=true", "hε=true", "hR=true", "hbound=true", "Theorem numerisch anwendbar=true")))
        initial_curve = page.get_attribute("#exp-curve", "d") or ""
        check("browser initial SVG curve", len(initial_curve) > 100 and page.get_attribute("#exp-current-point", "r") == "7")

        expected = {
            "standard": ("2.07944154168", "0.244912856506", True),
            "second": ("0.34657359028", "0.496585303791", True),
            "threshold": ("2.07944154168", "0.25", True),
            "negative": ("-0.17328679514", "0.5", True),
            "below": ("2.07944154168", "0.735758882343", False),
            "invalid": ("NaN", "NaN", False),
        }
        for name, (threshold, bound, applicable) in expected.items():
            page.click(f'[data-exp-preset="{name}"]')
            check(f"preset {name} threshold", threshold in page.inner_text("#exp-threshold"), page.inner_text("#exp-threshold"))
            check(f"preset {name} bound", bound in page.inner_text("#exp-bound"), page.inner_text("#exp-bound"))
            applicability = page.inner_text("#exp-applicability")
            check(f"preset {name} applicability", applicability.startswith("Alle Hypothesen") if applicable
                  else applicability.startswith("Mindestens eine"), applicability)
            conclusion = page.inner_text("#exp-conclusion")
            if applicable:
                check(f"preset {name} conclusion", "numerisch bestätigt" in conclusion, conclusion)
            else:
                check(f"preset {name} no theorem conclusion", "Keine Theorem-Konklusion anwendbar" in conclusion, conclusion)
                check(f"preset {name} not counterexample", "Kein Gegenbeispiel" in page.inner_text("#exp-calc"))
        page.click('[data-exp-preset="below"]')
        check("below threshold SVG remains mathematically labelled", "Kein Gegenbeispiel" in page.inner_text("#exp-calc")
              and "Theorem nicht anwendbar" in page.inner_text("#exp-applicability"))
        page.click('[data-exp-preset="invalid"]')
        check("invalid beta has no fabricated curve", (page.get_attribute("#exp-curve", "d") or "") == ""
              and page.get_attribute("#exp-current-point", "r") == "0")

        page.click('[data-exp-preset="standard"]')
        old_plot_label = page.locator("#exp-plot-label").text_content()
        old_bound = page.inner_text("#exp-bound")
        page.locator("#exp-c").fill("3")
        page.locator("#exp-c").dispatch_event("input")
        # The plot deliberately rescales both axes; normalized paths and points
        # can remain at the same relative coordinates. Require the mathematical
        # readouts and the explicit dynamic axis/threshold label to update.
        check("free C input recomputes threshold and plot readouts", page.inner_text("#exp-threshold") != "R_* = 2.07944154168"
              and page.inner_text("#exp-bound") != old_bound
              and page.locator("#exp-plot-label").text_content() != old_plot_label
              and "2.484906649788" in page.locator("#exp-plot-label").text_content())
        page.locator("#exp-r-slider").evaluate("el => { el.value = '2.5'; el.dispatchEvent(new Event('input', {bubbles:true})); }")
        check("R slider synchronizes number input", page.locator("#exp-r").input_value() == "2.5"
              and "R=2.5" in page.inner_text("#exp-calc"))
        page.locator("#exp-r").fill("2.1")
        page.locator("#exp-r").dispatch_event("input")
        check("R number synchronizes slider", page.locator("#exp-r-slider").input_value() == "2.1")
        page.locator("#exp-r").fill("10")
        page.locator("#exp-r").dispatch_event("input")
        check("R outside initial slider range stays synchronized", page.locator("#exp-r-slider").input_value() == "10"
              and float(page.locator("#exp-r-slider").get_attribute("max")) >= 10)
        page.locator("#exp-r").fill("2.1")
        page.locator("#exp-r").dispatch_event("input")

        page.click('[data-exp-preset="standard"]')
        check("player initial", page.inner_text("#exp-step-count") == "Schritt 1/5")
        page.click("#exp-next")
        check("player next", page.inner_text("#exp-step-count") == "Schritt 2/5"
              and page.inner_text("#step-formula").startswith("Schritt 2"))
        page.click("#exp-prev")
        check("player previous", page.inner_text("#exp-step-count") == "Schritt 1/5")
        page.click('[data-exp-step="4"]')
        check("player direct selection", page.inner_text("#exp-step-count") == "Schritt 5/5"
              and page.locator("#exp-timeline").input_value() == "4")
        page.locator("#exp-timeline").evaluate("el => { el.value = '2'; el.dispatchEvent(new Event('input', {bubbles:true})); }")
        check("player timeline", page.inner_text("#exp-step-count") == "Schritt 3/5")
        page.locator("#proof-player").focus()
        page.keyboard.press("ArrowRight")
        check("player keyboard next", page.inner_text("#exp-step-count") == "Schritt 4/5")
        page.keyboard.press("ArrowLeft")
        check("player keyboard previous", page.inner_text("#exp-step-count") == "Schritt 3/5")
        page.locator("#exp-speed").evaluate("el => { el.value = '500'; el.dispatchEvent(new Event('input', {bubbles:true})); }")
        page.click("#exp-play")
        page.wait_for_timeout(650)
        page.click("#exp-pause")
        stopped_count = page.inner_text("#exp-step-count")
        page.wait_for_timeout(650)
        check("player auto and pause", stopped_count != "Schritt 3/5"
              and page.inner_text("#exp-step-count") == stopped_count, stopped_count)
        page.click("#exp-restart")
        check("player restart", page.inner_text("#exp-step-count") == "Schritt 1/5")
        page.click("#exp-fullscreen")
        check("player fullscreen enters", page.evaluate("document.fullscreenElement !== null"))
        page.click("#exp-fullscreen")
        check("player fullscreen exits", page.evaluate("document.fullscreenElement === null"))
        check("player visualization synchronization", page.locator("#lab-panel").get_attribute("data-active-step") == "0"
              and "Schritt 1" in page.inner_text("#step-formula"))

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
        check("same-origin links exercised", checked_links >= 10, checked_links)
        page.screenshot(path=str(out / "desktop.png"), full_page=True)
        report["screenshots"].append("desktop.png")

        mobile = browser.new_page(viewport={"width": 390, "height": 844}, is_mobile=True)
        mobile.on("console", lambda m: report["consoleErrors"].append("mobile: " + m.text) if m.type == "error" else None)
        mobile.on("pageerror", lambda e: report["pageErrors"].append("mobile: " + str(e)))
        mobile.on("response", lambda r: report["responseErrors"].append(f"mobile {r.status} {r.url}") if r.status >= 400 else None)
        mobile.goto(f"{base}/{PAGE_REL}", wait_until="networkidle")
        check("mobile page and declaration", mobile.locator("#theorem-detail h1 code").inner_text() == "exp_bound_small")
        check("mobile no horizontal overflow", mobile.evaluate("document.documentElement.scrollWidth <= window.innerWidth + 1"),
              mobile.evaluate("({scroll:document.documentElement.scrollWidth,inner:window.innerWidth})"))
        check("mobile controls and player present", mobile.locator("#exp-c").count() == 1
              and mobile.locator("#exp-next").count() == 1 and mobile.locator(".site-nav").count() == 1)
        mobile.click('[data-exp-preset="negative"]')
        check("mobile interaction recomputes", "-0.17328679514" in mobile.inner_text("#exp-threshold"))
        mobile.click("#exp-next")
        check("mobile player interaction", mobile.inner_text("#exp-step-count") == "Schritt 2/5")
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
