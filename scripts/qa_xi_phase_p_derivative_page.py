#!/usr/bin/env python3
"""Independent mathematics and Chromium QA for RHPhaseParity.P_derivative.

Usage: python3 scripts/qa_xi_phase_p_derivative_page.py BASE_URL OUT_DIR
Fixed (x,t) pairs and h presets are evaluated against independent 50-dps
mpmath derivatives. Numerical agreement is not a proof or an RH claim.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys
import urllib.request
import urllib.parse

from mpmath import diff, gamma, mp, mpc, mpf, pi, zeta
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NAME = "RHPhaseParity.P_derivative"
UNIT = "p_derivative-031384e8ce"
PAGE_REL = "proofs/xi-phase-p-derivative.html"
PIN_REL = "data/proof-atlas/kernel-exports/xi_phase_p_derivative.jsonl"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"
PAIRS = (("0.25", "0"), ("0", "0"), ("-0.25", "0"),
         ("0", "14.134725141734695"), ("0.2", "-5"))
mp.dps = 50


def xi(s):
    return s * (s - 1) / 2 * pi ** (-s / 2) * gamma(s / 2) * zeta(s)


def reference(x, t):
    point = mpf(1) / 2 + mpf(x) + mpc(0, 1) * mpf(t)
    X = xi(point)
    Xp = diff(lambda u: xi(point + u), mpf(0))
    Xpp = diff(lambda u: xi(point + u), mpf(0), 2)
    P = (Xp * X.conjugate()).real
    product = (Xpp * X.conjugate()).real
    norm = abs(Xp) ** 2
    return {"X": X, "Xp": Xp, "Xpp": Xpp, "P": float(P), "product": float(product),
            "norm": float(norm), "direct": float(product + norm)}


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"base": base, "unit": UNIT, "page": PAGE_REL, "checks": [],
              "consoleErrors": [], "pageErrors": [], "responseErrors": [], "screenshots": [],
              "fixedInputs": {"pairs": [list(pair) for pair in PAIRS], "hPresets": [1e-1, 1e-2, 1e-3, 1e-4, 1e-5],
                              "defaultH": 1e-3, "mpmathDps": 50, "derivativeRelTolerance": 2e-3,
                              "derivativeAbsTolerance": 2e-7, "residualAbsTolerance": 1e-6, "fitting": False}}

    def check(name, condition, detail=""):
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)})

    def close(actual, wanted, rel=2e-3, absol=2e-7):
        return actual is not None and math.isclose(actual, wanted, rel_tol=rel, abs_tol=absol)

    def field(text, prefix):
        for line in text.splitlines():
            if line.startswith(prefix):
                match = re.search(NUMBER, line.split("=", 1)[1] if "=" in line else line)
                return float(match.group(0)) if match else None
        return None

    def values(text):
        return {key: field(text, prefix) for key, prefix in {
            "x": "x=", "t": "t=", "h": "h=", "P": "P(x,t)=",
            "central": "ZentralerQuotient=", "direct": "ProduktregelD=",
            "product": "Produktterm=", "norm": "Normterm=", "residual": "Residuum=",
            "ReXp": "Re Xp=", "ImXp": "Im Xp=", "ReXpp": "Re Xpp=", "ImXpp": "Im Xpp=",
        }.items()}

    def set_range(page, selector, value):
        page.locator(selector).evaluate("(el,value)=>{el.value=String(value);el.dispatchEvent(new Event('input',{bubbles:true}));}", value)

    pin_path = ROOT / PIN_REL
    pin_records = [json.loads(line) for line in pin_path.read_text(encoding="utf-8").splitlines() if line.startswith("{")]
    check("exactly one kernel pin record", len(pin_records) == 1, len(pin_records))
    record = pin_records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module and theorem kind", record.get("module") == "XiPhase" and record.get("kind") == "theorem")
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("dependency counts frozen", len(record.get("typeDeps", [])) == 91 and len(record.get("proofDeps", [])) == 177)
    check("standard axioms only", set(record.get("axioms", [])) == {"Classical.choice", "Quot.sound", "propext"}, record.get("axioms"))
    required = ["RHPhaseParity.X_horizontal", "RHPhaseParity.X_entire", "HasDerivAt.comp_ofReal",
                "HasDerivAt.add_const", "hasDerivAt_id'", "HasDerivAt.comp", "HasDerivAt.mul",
                "HasDerivAt.star", "Complex.reCLM", "Complex.mul_conj", "Complex.normSq_eq_norm_sq",
                "HasFDerivAt.comp_hasDerivAt"]
    check("required product-rule dependencies present", all(x in record["proofDeps"] for x in required))
    forbidden = [NAME, "RHPhaseParity.A_second", "RHPhaseParity.A_derivative",
                 "RHPhaseParity.laguerre_boundary", "RHPhaseParity.laguerre_limit",
                 "RiemannHypothesis", "RHPhaseParity.rh_of_P_region", "sorryAx"]
    check("forbidden/circular proof dependencies absent", all(x not in record["proofDeps"] for x in forbidden))
    source_path = ROOT.parent / "beweise-repo/forschung/riemann/xi/XiPhase.lean"
    source = source_path.read_text(encoding="utf-8")
    target = "\n".join(source.splitlines()[73:82])
    check("exact target block in source", target.startswith("theorem P_derivative (x t : ℝ) :") and target in source)
    summary_path = ROOT / "data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722/evidence-summary.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    check("formal evidence green but curation not presumed", summary.get("ok") is True and summary.get("status") == "FORMAL_VERIFIED_CURATION_PENDING")
    reference_path = ROOT / "data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722/numerical-references.json"
    references = json.loads(reference_path.read_text(encoding="utf-8"))
    reference_script = ROOT / "scripts/reference_xi_phase_p_derivative.py"
    report["numericalReferenceSha256"] = sha_bytes(reference_path.read_bytes())
    check("versioned 60-dps numerical references", references.get("mpmathDps") == 60 and len(references.get("rows", [])) == 5
          and references.get("generatorSha256") == sha_bytes(reference_script.read_bytes())
          and references.get("fixedInputs", {}).get("fitting") is False)
    check("fixed reference pairs match QA", [tuple(row[key] for key in ("x", "t")) for row in references["rows"]] == [("0", "0"), ("0.25", "0"), ("-0.25", "0"), ("0", "14.134725141734695"), ("0.2", "-5")])
    curation_path = ROOT / "data/proof-atlas/curation" / f"{UNIT}.json"
    curation = json.loads(curation_path.read_text(encoding="utf-8"))
    review_dir = ROOT / "data/proof-atlas/review"
    review_text = (review_dir / "xi-phase-p-derivative.md").read_text(encoding="utf-8")
    check("curation identity and page match", curation.get("id") == UNIT and curation.get("detailPage", {}).get("path") == PAGE_REL)
    if curation.get("derivationVerified") is True:
        # The honest review chain splits bindings across records: turn 1 records
        # LOCAL_L0_PASS and binds the turn-1 page revision, pin and target run;
        # the delta record binds the CURRENT page revision; later turns confirm
        # curation binding, redaction and final bindings. This check is strictly
        # stronger than a single-marker check: every link must be present.
        page_sha = sha_bytes((ROOT / PAGE_REL).read_bytes())
        delta_text = (review_dir / "xi-phase-p-derivative-delta.md").read_text(encoding="utf-8")
        turn3_text = (review_dir / "xi-phase-p-derivative-delta2.md").read_text(encoding="utf-8")
        turn5_text = (review_dir / "xi-phase-p-derivative-redaction-delta2.md").read_text(encoding="utf-8")
        turn6_text = (review_dir / "xi-phase-p-derivative-final-bindings.md").read_text(encoding="utf-8")
        pending_text = (review_dir / "xi-phase-p-derivative-pending.md").read_text(encoding="utf-8")
        check("verified curation has complete honest review chain bound to page",
              curation.get("review", {}).get("status") == "verified"
              and "Verdict: LOCAL_L0_PASS" in review_text and "derivationVerified: true" in review_text
              and "derivationVerified: true" in delta_text and page_sha in delta_text
              and "CURATION BINDING CONFIRMED" in turn3_text
              and "REDACTION DELTA CONFIRMED" in turn5_text
              and "FINAL BINDINGS CONFIRMED" in turn6_text
              and "Verdict: PENDING" in pending_text)
    else:
        check("pending curation does not claim verified review", curation.get("review", {}).get("status") == "pending"
              and curation.get("publicEvidence") is None and "Verdict: PENDING" in review_text)

    local_bytes = (ROOT / PAGE_REL).read_bytes()
    local_sha = sha_bytes(local_bytes)
    report["localPageSha256"] = local_sha
    with urllib.request.urlopen(base + "/" + PAGE_REL, timeout=60) as response:
        served_bytes = response.read()
        status = response.status
    served_sha = sha_bytes(served_bytes)
    report["servedPageSha256"] = served_sha
    report["httpStatus"] = status
    check("HTTP 200", status == 200, status)
    check("served bytes byte-identical to local page", served_bytes == local_bytes, {"local": local_sha, "served": served_sha})
    evidence_links = []
    for href in re.findall(r"href=[\"']([^\"']+)[\"']", local_bytes.decode("utf-8")):
        parsed = urllib.parse.urlsplit(href)
        if parsed.scheme or not parsed.path:
            continue
        relative = os.path.normpath(os.path.join("proofs", urllib.parse.unquote(parsed.path))).replace(os.sep, "/")
        if relative.startswith("../"):
            evidence_links.append({"href": href, "exists": False, "reason": "path-escapes-root"})
            continue
        target_path = ROOT / relative
        evidence_links.append({"href": href, "path": relative, "exists": target_path.is_file()})
    report["localEvidenceLinks"] = evidence_links
    check("every linked local evidence/asset path exists", all(item["exists"] for item in evidence_links),
          [item for item in evidence_links if not item["exists"]])

    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
                                             headless=True, args=["--no-sandbox"])
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        page.on("console", lambda msg: report["consoleErrors"].append({"type": msg.type, "text": msg.text}) if msg.type == "error" else None)
        page.on("pageerror", lambda error: report["pageErrors"].append(str(error)))
        page.on("response", lambda response: report["responseErrors"].append({"status": response.status, "url": response.url}) if response.status >= 400 else None)
        page.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(2500)
        check("six individually authored steps", page.locator(".step").count() == 6, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("exact declaration name visible", NAME in body)
        check("elaborated type visible", "HasDerivAt" in body and "deriv (deriv RHPhaseParity.X)" in body)
        check("no RH proof badge", "KEIN RH-BEWEIS" in body)
        check("badge distinguishes coordinator reproduction", "COORDINATOR-REPRODUKTION" in body and "FORMAL VERIFIZIERT" not in body)
        check("versioned reference rows rendered", page.locator("tr[id^='ref-row-']").count() == 5
              and all(row["displayP"] in body and row["displayDerivative"] in body and row["displayCentral"] in body for row in references["rows"]))
        check("complete English section", page.locator("section#english[lang='en']").count() == 1 and "Complete derivation" in body)
        check("shared portal shell", page.locator("main[data-portal-shell='20261222.4']").count() == 1
              and page.locator("nav.site-nav").count() == 1 and page.locator("footer.footer").count() == 1)
        check("Proofs navigation current", page.locator(".nav-links a[aria-current='page']").inner_text() == "Proofs")
        check("breadcrumb present", page.locator("nav.breadcrumbs").count() == 1 and "XiPhase.lean" in page.locator("nav.breadcrumbs").inner_text())
        lean_text = page.locator("#lean-proof").inner_text()
        check("original target block preserved on page", target in lean_text)
        check("dependency details complete", page.locator("details").count() >= 4 and "91 typeDeps" in body and "177 proofDeps" in body)
        check("no horizontal overflow desktop", page.evaluate("document.documentElement.scrollWidth<=document.documentElement.clientWidth"),
              page.evaluate("[document.documentElement.scrollWidth,document.documentElement.clientWidth]"))

        def check_point(x, t, preset=False):
            if preset:
                page.locator(f"[data-x='{x}'][data-t='{t}']").click()
            else:
                set_range(page, "#x", x)
                set_range(page, "#t", t)
            set_range(page, "#logh", -3)
            page.wait_for_timeout(1800)
            got = values(page.locator("#calc").inner_text())
            ref = reference(x, t)
            report.setdefault("references", {})[f"{x},{t}"] = {key: str(value) for key, value in ref.items()}
            label = f"({x},{t})"
            check(label + " x displayed", close(got["x"], float(x), rel=0, absol=1e-9), got["x"])
            check(label + " t displayed", close(got["t"], float(t), rel=0, absol=1e-9), got["t"])
            check(label + " P matches mpmath", close(got["P"], ref["P"]), {"browser": got["P"], "mpmath": ref["P"]})
            check(label + " central quotient matches mpmath", close(got["central"], ref["direct"]), {"browser": got["central"], "mpmath": ref["direct"]})
            check(label + " product rule matches mpmath", close(got["direct"], ref["direct"]), {"browser": got["direct"], "mpmath": ref["direct"]})
            check(label + " product term matches mpmath", close(got["product"], ref["product"], rel=5e-3), {"browser": got["product"], "mpmath": ref["product"]})
            check(label + " norm term matches mpmath", close(got["norm"], ref["norm"], rel=5e-3), {"browser": got["norm"], "mpmath": ref["norm"]})
            check(label + " browser paths agree", close(got["central"], got["direct"], rel=5e-3, absol=1e-6), {"central": got["central"], "direct": got["direct"]})
            check(label + " residual is small", abs(got["residual"]) < 1e-6, got["residual"])
            return got

        positive = check_point("0.25", "0")
        check("default h is 1e-3", close(positive["h"], 1e-3, rel=0, absol=1e-15), positive["h"])
        check("h convergence table has five actual rows", page.locator("#h-rows tr").count() == 5)
        check("h plot and complex plot rendered", bool(page.locator("#central-curve").get_attribute("d"))
              and bool(page.locator("#direct-curve").get_attribute("d")) and page.locator("#xp-arrow").get_attribute("x2") != "360")
        zero = check_point("0", "0", preset=True)
        negative = check_point("-0.25", "0", preset=True)
        check("P is numerically odd at x=±1/4", close(positive["P"], -negative["P"], rel=5e-3, absol=1e-7), {"plus": positive["P"], "minus": negative["P"]})
        check("derivative is numerically even at x=±1/4", close(positive["direct"], negative["direct"], rel=5e-3, absol=1e-7), {"plus": positive["direct"], "minus": negative["direct"]})
        check("P(0,0) is near zero while derivative is nonzero", abs(zero["P"]) < 1e-6 and zero["direct"] > 1e-3, zero)
        near_zero = check_point("0", "14.134725141734695", preset=True)
        check("zero-ordinate preset is numerical only and norm term positive", abs(near_zero["P"]) < 1e-5 and near_zero["norm"] > 0, near_zero)
        check_point("0.2", "-5", preset=True)

        set_range(page, "#x", 0.25)
        set_range(page, "#t", 0)
        set_range(page, "#logh", -1)
        page.wait_for_timeout(1500)
        large_h = values(page.locator("#calc").inner_text())
        check("large h input updates actual value", close(large_h["h"], 1e-1, rel=0, absol=1e-12), large_h["h"])
        set_range(page, "#logh", -5)
        page.wait_for_timeout(1500)
        small_h = values(page.locator("#calc").inner_text())
        check("small h input updates actual value", close(small_h["h"], 1e-5, rel=0, absol=1e-15), small_h["h"])
        check("h variation changes derivative estimate or residual", large_h["direct"] != small_h["direct"] or large_h["residual"] != small_h["residual"], {"large": large_h, "small": small_h})
        check("all h-variation outputs remain finite", all(math.isfinite(value) for value in small_h.values() if value is not None), small_h)
        page.locator("#h-rows tr").nth(2).locator("button").click()
        page.wait_for_timeout(1200)
        chosen = values(page.locator("#calc").inner_text())
        check("table h selection wires to laboratory", close(chosen["h"], 1e-3, rel=0, absol=1e-12), chosen["h"])

        page.locator("#reset").click()
        page.wait_for_timeout(250)
        check("player reset selects first step", "step-panel-0" in (page.locator(".step.active").get_attribute("id") or ""))
        page.locator("#next").click()
        page.wait_for_timeout(250)
        check("player next selects second step", "step-panel-1" in (page.locator(".step.active").get_attribute("id") or ""))
        set_range(page, "#step-slider", 5)
        page.wait_for_timeout(250)
        check("player direct step selection works", "step-panel-5" in (page.locator(".step.active").get_attribute("id") or ""))
        page.locator("#prev").click()
        page.wait_for_timeout(250)
        check("player previous works", "step-panel-4" in (page.locator(".step.active").get_attribute("id") or ""))
        page.locator("#play").click()
        page.wait_for_timeout(250)
        check("player automatic playback toggles", "Pause" in page.locator("#play").inner_text() or "▶" not in page.locator("#play").inner_text(), page.locator("#play").inner_text())
        page.locator("#play").click()
        check("player speed and fullscreen controls present", page.locator("#speed").count() == 1 and page.locator("#fullscreen").count() == 1)

        old_theme = page.locator("html").get_attribute("data-theme")
        page.locator("[data-theme-toggle]").first.click()
        page.wait_for_timeout(250)
        check("theme toggle changes state", page.locator("html").get_attribute("data-theme") != old_theme, {"before": old_theme, "after": page.locator("html").get_attribute("data-theme")})
        screenshot = out / "desktop.png"
        page.screenshot(path=str(screenshot), full_page=True)
        report["screenshots"].append(screenshot.name)
        page.set_viewport_size({"width": 390, "height": 844})
        page.wait_for_timeout(400)
        check("no horizontal overflow mobile", page.evaluate("document.documentElement.scrollWidth<=document.documentElement.clientWidth"),
              page.evaluate("[document.documentElement.scrollWidth,document.documentElement.clientWidth]"))
        toggle = page.locator(".menu-toggle")
        before = toggle.get_attribute("aria-expanded")
        toggle.click()
        page.wait_for_timeout(250)
        check("mobile navigation toggles", toggle.get_attribute("aria-expanded") != before, {"before": before, "after": toggle.get_attribute("aria-expanded")})
        screenshot = out / "mobile.png"
        page.screenshot(path=str(screenshot), full_page=True)
        report["screenshots"].append(screenshot.name)
        browser.close()

    check("no JavaScript page errors", not report["pageErrors"], report["pageErrors"])
    check("no console errors", not report["consoleErrors"], report["consoleErrors"])
    check("no failed resource responses", not report["responseErrors"], report["responseErrors"])
    report["ok"] = all(item["ok"] for item in report["checks"])
    report["checkCount"] = len(report["checks"])
    report["passed"] = sum(1 for item in report["checks"] if item["ok"])
    report["total"] = len(report["checks"])
    report["pageSha256"] = local_sha
    report["qaScriptSha256"] = sha_bytes(Path(__file__).read_bytes())
    report["failedChecks"] = [item for item in report["checks"] if not item["ok"]]
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("QA_OK" if report["ok"] else "QA_FAILED", report["checkCount"], "checks")
    print("REPORT", out / "report.json")
    print("PAGE_SHA256", local_sha)
    if not report["ok"]:
        print(json.dumps(report["failedChecks"], ensure_ascii=False, indent=2))
        raise SystemExit(1)


if __name__ == "__main__":
    main()
