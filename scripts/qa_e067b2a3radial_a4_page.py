#!/usr/bin/env python3
"""Browser and independent mathematics QA for E067B2A3Radial.a4.

Usage: python3 scripts/qa_e067b2a3radial_a4_page.py BASE_URL OUT_DIR
BASE_URL is the portal base, not the full proof URL. References are computed
independently with Fraction and math.sqrt; no reference is imported from the
page JavaScript. Lean's total Real.sqrt is modeled as zero for x <= 0 only for
this definition's construction checks, not as a physical domain claim.
"""

import hashlib
import json
import math
import os
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path
from urllib.parse import urlparse

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NAME = "E067B2A3Radial.a4"
MODULE = "E067B2A3Radial"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"
PAGE_REL = "proofs/e067b2a3radial-a4.html"
BUILDER_REL = "scripts/build_e067b2a3radial_a4_page.py"
QA_REL = "scripts/qa_e067b2a3radial_a4_page.py"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def refs(args):
    """Independent exact/float reference for linear profile coefficients."""
    a, b, c, d, e, g, r = [Fr(x) for x in args]
    f = a * r + b
    h = c * r + d
    phi = e * r + g
    rad = f * h
    F = 2 - phi
    exact_q = None
    if rad <= 0:
        exact_q = Fr(0)  # Lean totalization; rad=0 also has ordinary sqrt=0.
    else:
        rn = math.isqrt(rad.numerator)
        rd = math.isqrt(rad.denominator)
        if rn * rn == rad.numerator and rd * rd == rad.denominator:
            exact_q = Fr(rn, rd)
    q_float = float(exact_q) if exact_q is not None else math.sqrt(float(rad))
    a4_exact = F * exact_q / 2 if exact_q is not None else None
    altered_exact = F * exact_q if exact_q is not None else None
    return {"a": a, "b": b, "c": c, "d": d, "e": e, "g": g, "r": r,
            "f_r": f, "h_r": h, "phi_r": phi, "radicand": rad, "F_r": F,
            "q_exact": exact_q, "a4_exact": a4_exact, "altered_exact": altered_exact,
            "q_r": q_float, "a4": float(F) * q_float / 2,
            "altered_without_div_two": float(F) * q_float,
            "altered_residual": float(F) * q_float / 2 - float(F) * q_float}


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"base": base, "unit": "a4-d8afd8733f", "checks": [], "consoleErrors": [],
              "pageErrors": [], "responseErrors": [], "screenshots": []}
    main.report = report
    main.out = out

    def write_report():
        report["ok"] = (all(item["ok"] for item in report["checks"])
                        and not report["consoleErrors"] and not report["pageErrors"]
                        and not report["responseErrors"])
        report["passed"] = sum(1 for item in report["checks"] if item["ok"])
        report["total"] = len(report["checks"])
        (out / "report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    def check(name, condition, detail=""):
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)})
        if not condition:
            report["failure"] = name
            write_report()
            raise AssertionError(f"{name}: {detail}")

    def close(actual, wanted, rel=1e-9, absol=1e-12):
        return actual is not None and math.isclose(actual, float(wanted), rel_tol=rel, abs_tol=absol)

    def field(text, key):
        prefix = key + " ="
        for line in text.splitlines():
            if line.startswith(prefix):
                tokens = line[len(prefix):].strip().split()
                token = tokens[0] if tokens else ""
                return float(token) if re.fullmatch(NUMBER, token) else None
        return None

    def values(text, keys):
        return {key: field(text, key) for key in keys}

    def has_line(text, key):
        return any(line.startswith(key + " =") for line in text.splitlines())

    def set_input(page, selector, value):
        page.locator(selector).evaluate(
            "(el,value)=>{el.value=String(value);el.dispatchEvent(new Event('input',{bubbles:true}));}", value)

    def wire(page, label):
        page.on("console", lambda msg: report["consoleErrors"].append(
            {"page": label, "type": msg.type, "text": msg.text}) if msg.type == "error" else None)
        page.on("pageerror", lambda error: report["pageErrors"].append({"page": label, "text": str(error)}))
        page.on("response", lambda response: report["responseErrors"].append(
            {"page": label, "status": response.status, "url": response.url}) if response.status >= 400 else None)

    page_path = ROOT / PAGE_REL
    builder_path = ROOT / BUILDER_REL
    qa_path = ROOT / QA_REL
    page_sha = sha(page_path)
    builder_sha = sha(builder_path)
    qa_sha = sha(qa_path)
    report.update({"pageSha256": page_sha, "builderSha256": builder_sha, "qaScriptSha256": qa_sha,
                   "pagePath": PAGE_REL, "builderPath": BUILDER_REL})
    (out / "content-hashes.json").write_text(json.dumps({
        "page": {"path": PAGE_REL, "sha256": page_sha},
        "builder": {"path": BUILDER_REL, "sha256": builder_sha},
        "qaScript": {"path": QA_REL, "sha256": qa_sha},
    }, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    source_path = ROOT.parent / "beweise-repo/eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean"
    source = source_path.read_text(encoding="utf-8")
    check("source full sha256", sha(source_path) == "5be7d44901c9600fb618d82db33d3a0d10c0b88c0556219e9fd56775b1a1e5f7")
    check("source size", source_path.stat().st_size == 2765, source_path.stat().st_size)
    target = "noncomputable def a4 (f h φ : ℝ → ℝ) (r : ℝ) : ℝ := F φ r * q f h r / 2"
    check("exact target line in source", source.splitlines()[13] == target, source.splitlines()[13])

    pin_path = ROOT / "data/proof-atlas/kernel-exports/e067b2a3radial_a4.jsonl"
    pin_records = [json.loads(line) for line in pin_path.read_text(encoding="utf-8").splitlines() if line.startswith("{")]
    check("exactly one declaration kernel record", len(pin_records) == 1, len(pin_records))
    record = pin_records[0]
    check("kernel pin sha256", sha(pin_path) == "c0dc3feaff9615a0892c2c41d0dd50c2b5a4574143061a84ba3d21c48d9fdb8c")
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module and def kind", record.get("module") == MODULE and record.get("kind") == "def")
    check("exact elaborated type", record.get("elaboratedType") == "(Real → Real) → (Real → Real) → (Real → Real) → Real → Real", record.get("elaboratedType"))
    check("exact type dependencies", record.get("typeDeps") == ["Real"], record.get("typeDeps"))
    check("fourteen proof dependencies", len(record.get("proofDeps", [])) == 14, len(record.get("proofDeps", [])))
    check("required definition dependencies", all(dep in record.get("proofDeps", []) for dep in
          ["E067B2A3Radial.F", "E067B2A3Radial.q", "HDiv.hDiv", "HMul.hMul", "E067B2A3Radial.F._proof_1"]))
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"}, record.get("axioms"))
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("no self/TotDeriv/RH/sorry dependency", all(dep not in record.get("proofDeps", []) and dep not in record.get("axioms", [])
          for dep in [NAME, "TotDeriv.a4", "RiemannHypothesis", "sorryAx"]))

    ev = ROOT / "data/proof-atlas/evidence/a4_radial_d8afd8733f_0bf3722"
    run_bytes = []
    control_bytes = []
    for suffix in ("run1", "run2"):
        run = ev / f"official-{suffix}" / "reproduction.json"
        control = ev / f"official-control-{suffix}" / "reproduction.json"
        run_bytes.append(run.read_bytes())
        control_bytes.append(control.read_bytes())
        rr = json.loads(run.read_text(encoding="utf-8"))
        cr = json.loads(control.read_text(encoding="utf-8"))
        check(f"{suffix} official target green", rr["ok"] and rr["recordEqualsPin"] and rr["noSorryAx"] and rr["targetRecord"] == record)
        check(f"{suffix} complete 11/11 probe", rr["recordCount"] == 11 and rr["axiomProbe"]["coveredCount"] == rr["axiomProbe"]["declarationCount"] == 11 and rr["axiomProbe"]["targetFirst"])
        check(f"{suffix} control green", cr["ok"] and cr["contamination"]["whitelistRejected"] and cr["sorryControl"]["strictCompileRejected"] and cr["brokenTarget"]["strictCompileRejected"])
        check(f"{suffix} five construction checks not counterexamples", len(cr["constructionChecks"]) == 5 and len(cr["alteredStatementChecks"]) == 1 and "no counterexample" in cr["purpose"])
    check("official target reports byte-identical", run_bytes[0] == run_bytes[1])
    check("official control reports byte-identical", control_bytes[0] == control_bytes[1])
    probe_log = (ev / "official-run1/axiom-probe.log").read_text(encoding="utf-8")
    check("auxiliary warning preserved", "auto-generated auxiliary declaration" in probe_log and "F._proof_1" in probe_log and "warning:" in probe_log)
    check("strict compile log has no warning", "warning" not in (ev / "official-run1/compile.log").read_text(encoding="utf-8").lower())

    # Independent exact fixture anchors before browser navigation.
    default_args = (0, 4, 0, 9, 0, 1, 0)
    default = refs(default_args)
    check("independent default exact q=6", default["q_exact"] == 6 and default["q_r"] == 6)
    check("independent default exact a4=3", default["a4_exact"] == 3 and default["a4"] == 3)
    check("independent default altered=6", default["altered_exact"] == 6 and default["altered_residual"] == -3)
    unit = refs((0, 1, 0, 1, 0, 1, 0))
    check("independent unit exact a4=1/2", unit["a4_exact"] == Fr(1, 2) and unit["altered_exact"] == 1)
    negf = refs((0, 1, 0, 1, 0, 3, 0))
    check("independent negative F exact a4=-1/2", negf["F_r"] == -1 and negf["a4_exact"] == Fr(-1, 2))
    zero = refs((0, 0, 0, 5, 0, 0, 0))
    check("independent zero product", zero["radicand"] == 0 and zero["q_exact"] == 0 and zero["a4_exact"] == 0 and zero["F_r"] == 2)
    negative = refs((0, -1, 0, 1, 0, 0, 0))
    check("independent negative radicand totalized", negative["radicand"] == -1 and negative["q_exact"] == 0 and negative["a4_exact"] == 0)
    second = refs((1, 1, 2, 3, 1, 1, 2))
    check("independent irrational second fixture", second["radicand"] == 21 and second["q_exact"] is None and second["F_r"] == -1)
    check("independent sqrt21 literal", close(second["q_r"], math.sqrt(21), rel=0, absol=1e-15) and close(second["a4"], -math.sqrt(21) / 2, rel=0, absol=1e-15))

    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
                                             headless=True, args=["--no-sandbox"])
        context = browser.new_context(viewport={"width": 1440, "height": 1000})
        page = context.new_page()
        wire(page, "desktop")
        response = page.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(1200)
        check("page HTTP 200", response is not None and response.status == 200, response.status if response else None)
        check("exact title", "E067B2A3Radial.a4" in page.title(), page.title())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page shows declaration ID", "a4-d8afd8733f" in body)
        check("page shows elaborated type", record["elaboratedType"] in body)
        check("page marks definition not theorem", "KEIN THEOREM ODER BEWEIS" in body)
        check("page marks profiles as hypotheses", "The input profiles are hypotheses" in body and "not a derivation of the background from the action" in body)
        check("page disclaims physical clock selection", "Clock-Auswahl" in body and "Nicht bewiesen" in body)
        check("page disclaims RH/M1/SSZ closure", "Kein RH-, M1/T09- oder SSZ-Abschluss" in body)
        check("complete English section", page.locator("section#english[lang='en']").count() == 1 and "Complete construction" in page.locator("#english").inner_text())
        check("five individual construction steps", page.locator(".a4-step").count() == 5, page.locator(".a4-step").count())
        check("five direct step buttons", page.locator("[data-a4-step]").count() == 5)
        check("native main navigation exactly once", page.locator("nav.site-nav").count() == 1)
        nav_labels = page.locator("nav.site-nav .nav-links > a").all_inner_texts()
        check("native top-level navigation labels/order", nav_labels == ["Overview", "Proofs", "Proof Atlas", "Euler Controller"], nav_labels)
        group_labels = page.locator("nav.site-nav .nav-group > summary").all_inner_texts()
        check("native navigation groups/order", group_labels == ["Foundations", "Methods & labs", "Evidence", "Research map"], group_labels)
        submenu_hrefs = page.locator("nav.site-nav .nav-submenu > a").evaluate_all("els=>els.map(e=>e.getAttribute('href'))")
        check("native submenu preserves Theory/Tests/Evidence/Reproduce", all(href in submenu_hrefs for href in ("../theory.html", "../tests.html", "../evidence.html", "../reproducibility.html")), submenu_hrefs)
        check("Proofs active", page.locator("nav.site-nav a[aria-current='page']").inner_text() == "Proofs")
        check("theme control present", page.locator("[data-theme-toggle]").count() >= 1)
        check("breadcrumb present", page.locator("nav.breadcrumbs").count() == 1 and NAME in page.locator("nav.breadcrumbs").inner_text())
        check("native footer present", page.locator("footer").count() >= 1)
        check("portal shell version", page.locator("main[data-portal-shell='20261222.4']").count() == 1)
        check("no desktop horizontal overflow", page.evaluate("document.documentElement.scrollWidth<=document.documentElement.clientWidth"))
        check("original full Lean source rendered exactly", (page.locator("#lean-proof").text_content() or "").strip() == source.strip())
        check("original target line rendered exactly", (page.locator("#a4-target-source").text_content() or "").strip() == target)
        check("warning scope disclosed", "auxLemma" in body and "warningAsError" in body and "Instabilität" in body)
        check("no Nanoda upgrade claimed", "Kein neuer Nanoda-Replay" in body and "No new Nanoda replay" in page.locator("#english").inner_text())
        check("sister evidence bounded", "Sister-Exporte" in body and "Vergleichsevidenz" in body)
        check("no private paths in public HTML", not re.search(r"/(?:home|root|tmp)/", page_path.read_text(encoding="utf-8")))
        inline_scripts = "".join(page.locator("script:not([src])").all_inner_texts())
        check("no innerHTML or eval in individual script", ".innerHTML" not in inline_scripts and not re.search(r"\beval\s*\(", inline_scripts))

        # Every local HTML link/asset target exists; fragments are checked by shell QA separately.
        missing = []
        for attribute in ("href", "src"):
            for raw in page.locator(f"[{attribute}]").evaluate_all(f"(els)=>els.map(e=>e.getAttribute('{attribute}'))"):
                if not raw or raw.startswith(("http://", "https://", "mailto:", "data:", "#")):
                    continue
                parsed = urlparse(raw)
                candidate = (page_path.parent / parsed.path).resolve()
                try:
                    candidate.relative_to(ROOT.resolve())
                except ValueError:
                    missing.append(raw + ":outside-root")
                    continue
                if not candidate.exists():
                    missing.append(raw)
        check("all local link and asset targets exist", not missing, missing)

        keys = ["a", "b", "c", "d", "e", "g", "r", "f_r", "h_r", "phi_r", "radicand", "F_r", "q_r", "a4", "altered_without_div_two", "altered_residual"]

        def check_values(label, args, exact_keys=True):
            text = page.locator("#a4-calc").inner_text()
            got = values(text, keys)
            ref = refs(args)
            check(label + ": finite true", "finite = true" in text, text[:160])
            for key in keys:
                wanted = ref[key]
                check(label + f": {key} matches independent reference", close(got[key], wanted), {"browser": got[key], "reference": str(wanted)})
            if exact_keys:
                for key in ("f_r", "h_r", "phi_r", "radicand", "F_r"):
                    check(label + f": exact rational anchor {key}", Fr(str(got[key])) == ref[key], (got[key], str(ref[key])))
            return got, ref, text

        got, ref, text = check_values("default", default_args)
        check("default independent literal a4=3", got["a4"] == 3 and ref["a4_exact"] == 3)
        check("default independent literal q=6", got["q_r"] == 6 and ref["q_exact"] == 6)
        check("default altered residual=-3", got["altered_residual"] == -3)
        check("default domain positive", "POSITIVER RADIKAND" in page.locator("#a4-domain").inner_text())
        default_q_path = page.locator("#a4-q-path").get_attribute("d")
        default_a4_path = page.locator("#a4-value-path").get_attribute("d")
        check("default q graph has 81 segments", default_q_path and default_q_path.count("L") == 80, len(default_q_path or ""))
        check("default a4 graph has 81 segments", default_a4_path and default_a4_path.count("L") == 80, len(default_a4_path or ""))
        check("default plot note 81 points", "81 Punkte" in page.locator("#a4-plot-note").inner_text() and "0/81" in page.locator("#a4-plot-note").inner_text())
        page.screenshot(path=str(out / "desktop-default.png"), full_page=True)
        report["screenshots"].append("desktop-default.png")

        page.locator("[data-a4-preset='unit']").click()
        got, ref, text = check_values("unit", (0, 1, 0, 1, 0, 1, 0))
        check("unit browser literal a4=0.5", got["a4"] == 0.5 and ref["a4_exact"] == Fr(1, 2))
        check("unit altered expression differs", got["altered_without_div_two"] == 1 and got["altered_residual"] == -0.5)

        page.locator("[data-a4-preset='negativeF']").click()
        got, ref, text = check_values("negative F", (0, 1, 0, 1, 0, 3, 0))
        check("negative F browser literal", got["F_r"] == -1 and got["a4"] == -0.5 and ref["a4_exact"] == Fr(-1, 2))

        page.locator("[data-a4-preset='zero']").click()
        got, ref, text = check_values("zero product", (0, 0, 0, 5, 0, 0, 0))
        check("zero product browser literals", got["radicand"] == 0 and got["q_r"] == 0 and got["a4"] == 0 and got["F_r"] == 2)
        check("zero domain badge", "NULLRADIKAND" in page.locator("#a4-domain").inner_text())

        page.locator("[data-a4-preset='negativeRadicand']").click()
        got, ref, text = check_values("negative radicand", (0, -1, 0, 1, 0, 0, 0))
        check("negative radicand browser literals", got["radicand"] == -1 and got["q_r"] == 0 and got["a4"] == 0 and got["F_r"] == 2)
        check("negative radicand domain badge", "NEGATIVER RADIKAND" in page.locator("#a4-domain").inner_text())
        check("negative radicand all 81 samples marked", "81/81" in page.locator("#a4-plot-note").inner_text(), page.locator("#a4-plot-note").inner_text())
        page.screenshot(path=str(out / "desktop-negative-radicand.png"), full_page=True)
        report["screenshots"].append("desktop-negative-radicand.png")

        page.locator("[data-a4-preset='second']").click()
        got, ref, text = check_values("irrational second", (1, 1, 2, 3, 1, 1, 2), exact_keys=False)
        check("second browser sqrt21 literal", close(got["q_r"], math.sqrt(21), rel=0, absol=1e-12) and close(got["a4"], -math.sqrt(21) / 2, rel=0, absol=1e-12))
        check("second graph marks negative intervals", re.search(r"negative Radikanden-Samples: [1-9]\d*/81", page.locator("#a4-plot-note").inner_text()) is not None, page.locator("#a4-plot-note").inner_text())

        # Manual sign change and actual graph/marker updates.
        manual = (1, -2, 0, 1, 0, 0, 3)
        for selector, value in zip(("#a4-a", "#a4-b", "#a4-c", "#a4-d", "#a4-e", "#a4-g", "#a4-r"), manual):
            set_input(page, selector, value)
        page.wait_for_timeout(150)
        got, ref, text = check_values("manual positive", manual)
        check("manual positive literal a4=1", got["f_r"] == 1 and got["q_r"] == 1 and got["a4"] == 1 and got["altered_without_div_two"] == 2)
        manual_q_path = page.locator("#a4-q-path").get_attribute("d")
        manual_marker = page.locator("#a4-r-marker").get_attribute("x1")
        check("manual input changes q graph", manual_q_path != default_q_path)
        check("manual r changes marker", manual_marker != "320", manual_marker)
        set_input(page, "#a4-r", 1)
        page.wait_for_timeout(150)
        got, ref, text = check_values("manual negative", (1, -2, 0, 1, 0, 0, 1))
        check("manual sign change reaches negative radicand", got["f_r"] == -1 and got["radicand"] == -1 and got["q_r"] == 0 and got["a4"] == 0)
        check("current r alone preserves function graph", page.locator("#a4-q-path").get_attribute("d") == manual_q_path)
        check("current r alone moves marker", page.locator("#a4-r-marker").get_attribute("x1") != manual_marker)
        set_input(page, "#a4-b", -3)
        page.wait_for_timeout(150)
        got, ref, text = check_values("manual coefficient change", (1, -3, 0, 1, 0, 0, 1))
        check("coefficient change updates function graph", page.locator("#a4-q-path").get_attribute("d") != manual_q_path)
        check("coefficient change recomputes values", got["f_r"] == -2 and got["radicand"] == -2 and got["q_r"] == 0 and got["a4"] == 0)

        page.locator("[data-a4-preset='invalid']").click()
        invalid_text = page.locator("#a4-calc").inner_text()
        check("invalid preset finite false", "finite = false" in invalid_text)
        for key in ("f_r", "h_r", "phi_r", "radicand", "F_r", "q_r", "a4", "altered_without_div_two", "altered_residual"):
            check(f"invalid preset {key} present and n/a", has_line(invalid_text, key) and field(invalid_text, key) is None)
        check("invalid preset status", "UNGÜLTIG" in page.locator("#a4-status").inner_text())
        check("invalid preset clears graphs", page.locator("#a4-q-path").get_attribute("d") == "" and page.locator("#a4-value-path").get_attribute("d") == "")
        set_input(page, "#a4-a", "1e308")
        set_input(page, "#a4-r", "1e308")
        check("overflow marked invalid", "finite = false" in page.locator("#a4-calc").inner_text() and "OVERFLOW" in page.locator("#a4-status").inner_text())
        set_input(page, "#a4-a", "")
        check("empty input marked invalid", "finite = false" in page.locator("#a4-calc").inner_text())

        # Construction player: direct, previous/next, timeline, auto/pause, keyboard, fullscreen.
        page.locator("[data-a4-preset='default']").click()
        page.locator("#a4-restart").click()
        check("player restart step 1", "Schritt 1/5" in page.locator("#a4-step-count").inner_text())
        page.locator("#a4-prev").click()
        check("player previous clamped at first", "Schritt 1/5" in page.locator("#a4-step-count").inner_text())
        page.locator("#a4-next").click()
        check("player next step 2", "Schritt 2/5" in page.locator("#a4-step-count").inner_text() and "F = 2" in page.locator("#a4-step-formula").inner_text())
        check("player step syncs lab", page.locator("#a4-lab").get_attribute("data-active-step") == "1")
        page.locator("[data-a4-step='2']").click()
        check("player direct q step", "Schritt 3/5" in page.locator("#a4-step-count").inner_text() and "Real.sqrt" in page.locator("#a4-step-formula").inner_text())
        check("player q graph highlighted", page.locator("#a4-q-path").get_attribute("opacity") == "1")
        page.locator("[data-a4-step='3']").click()
        check("player direct division step", "Schritt 4/5" in page.locator("#a4-step-count").inner_text() and "F·q/2" in page.locator("#a4-step-formula").inner_text())
        check("player division sync note", "a4" in page.locator("#a4-sync-note").inner_text() and "Differenz" in page.locator("#a4-sync-note").inner_text())
        page.locator("#a4-timeline").evaluate("el=>{el.value='4';el.dispatchEvent(new Event('input',{bubbles:true}));}")
        check("player timeline direct step 5", "Schritt 5/5" in page.locator("#a4-step-count").inner_text())
        page.locator("#a4-next").click()
        check("player next clamped at last", "Schritt 5/5" in page.locator("#a4-step-count").inner_text())
        page.locator("#a4-restart").click()
        set_input(page, "#a4-speed", 200)
        page.locator("#a4-play").click()
        page.wait_for_timeout(500)
        check("player automatic advances", page.locator("#a4-step-count").inner_text() != "Schritt 1/5", page.locator("#a4-step-count").inner_text())
        page.locator("#a4-pause").click()
        paused = page.locator("#a4-step-count").inner_text()
        page.wait_for_timeout(350)
        check("player pause stops", page.locator("#a4-step-count").inner_text() == paused)
        page.locator("#a4-restart").click()
        page.locator("#proof-player").focus()
        page.keyboard.press("ArrowRight")
        check("player keyboard right", "Schritt 2/5" in page.locator("#a4-step-count").inner_text())
        page.keyboard.press("ArrowLeft")
        check("player keyboard left", "Schritt 1/5" in page.locator("#a4-step-count").inner_text())
        page.keyboard.press("r")
        check("player keyboard restart", "Schritt 1/5" in page.locator("#a4-step-count").inner_text())
        page.locator("#a4-fullscreen").click()
        page.wait_for_timeout(150)
        check("player fullscreen enters", page.evaluate("!!document.fullscreenElement"))
        page.locator("#a4-fullscreen").click()
        page.wait_for_timeout(150)
        check("player fullscreen exits", page.evaluate("!document.fullscreenElement"))

        old_theme = page.evaluate("document.documentElement.dataset.theme||''")
        page.locator("[data-theme-toggle]").first.click()
        page.wait_for_timeout(100)
        new_theme = page.evaluate("document.documentElement.dataset.theme||''")
        check("theme toggle changes theme", new_theme != old_theme, {"before": old_theme, "after": new_theme})

        # Mobile/touch in a fresh context.
        mobile = browser.new_context(viewport={"width": 390, "height": 844}, has_touch=True, is_mobile=True)
        mp = mobile.new_page()
        wire(mp, "mobile")
        mresponse = mp.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mp.wait_for_timeout(800)
        check("mobile HTTP 200", mresponse is not None and mresponse.status == 200)
        check("mobile no horizontal overflow", mp.evaluate("document.documentElement.scrollWidth<=document.documentElement.clientWidth"), mp.evaluate("document.documentElement.scrollWidth"))
        check("mobile default value correct", field(mp.locator("#a4-calc").inner_text(), "a4") == 3)
        mp.locator("#a4-next").tap()
        check("mobile touch player next", "Schritt 2/5" in mp.locator("#a4-step-count").inner_text())
        mp.locator(".menu-toggle").tap()
        check("mobile navigation opens", mp.locator(".menu-toggle").get_attribute("aria-expanded") == "true")
        mp.screenshot(path=str(out / "mobile.png"), full_page=True)
        report["screenshots"].append("mobile.png")
        mobile.close()
        context.close()
        browser.close()

    check("no console errors", not report["consoleErrors"], report["consoleErrors"])
    check("no page errors", not report["pageErrors"], report["pageErrors"])
    check("no response errors", not report["responseErrors"], report["responseErrors"])
    write_report()
    print("RADIAL_A4_QA_OK", report["passed"], "/", report["total"])
    print("REPORT", out / "report.json")
    print("REPORT_SHA256", sha(out / "report.json"))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        if hasattr(main, "report") and hasattr(main, "out"):
            main.report["unexpectedException"] = str(error)
            main.report["ok"] = False
            (main.out / "report.json").write_text(json.dumps(main.report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"RADIAL_A4_QA_FAILED {error}", file=sys.stderr)
        sys.exit(1)
