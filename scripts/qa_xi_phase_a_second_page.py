#!/usr/bin/env python3
"""Browser and independent mathematics QA for RHPhaseParity.A_second.

Usage: python3 scripts/qa_xi_phase_a_second_page.py BASE_URL OUT_DIR
BASE_URL is the portal base, local or public. Fixed inputs are t/h presets and
50-digit mpmath references computed independently from the browser arithmetic.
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
from mpmath import re as mp_re
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NAME = "RHPhaseParity.A_second"
PAGE_REL = "proofs/xi-phase-a-second.html"
PIN_REL = "data/proof-atlas/kernel-exports/xi_phase_a_second.jsonl"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"
mp.dps = 50


def xi_mp(s):
    return s * (s - 1) / 2 * pi ** (-s / 2) * gamma(s / 2) * zeta(s)


def A_mp(t):
    return mp_re(xi_mp(mpf(1) / 2 + mpc(0, 1) * mpf(t)))


def reference(t):
    t = mpf(t)
    a = A_mp(t)
    ap = diff(A_mp, t)
    app = diff(A_mp, t, 2)
    xpp = diff(lambda u: xi_mp(mpf(1) / 2 + u + mpc(0, 1) * t), mpf(0), 2)
    return {"A": float(a), "Ap": float(ap), "App": float(app),
            "minusReXpp": float(-xpp.real),
            "rotatedRe": float((mpc(0, 1) * mpc(0, 1) * xpp).real)}


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"base": base, "unit": "a_second-1c16dda788", "page": PAGE_REL, "checks": [], "consoleErrors": [],
              "pageErrors": [], "responseErrors": [], "screenshots": [],
              "fixedInputs": {"tPresets": [0, 5, -5, 14.134725141734695, 21.022039638771552],
                              "hPresets": [1e-1, 1e-2, 1e-3, 1e-4, 1e-5], "mpmathDps": 50,
                              "derivativeRelTolerance": 1e-4, "derivativeAbsTolerance": 1e-7,
                              "fitting": False}}

    def check(name, condition, detail=""):
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)})

    def close(actual, wanted, rel=2e-5, absol=2e-8):
        return actual is not None and math.isclose(actual, wanted, rel_tol=rel, abs_tol=absol)

    def field(text, prefix):
        for line in text.splitlines():
            if line.startswith(prefix):
                match = re.search(NUMBER, line.split("=", 1)[1] if "=" in line else line)
                return float(match.group(0)) if match else None
        return None

    def values(text):
        return {key: field(text, prefix) for key, prefix in {
            "t": "t=", "h": "h=", "A": "A(t)=", "d2A": "ZweiteZentraldifferenz=",
            "minusReXpp": "minusReXpp=", "rotatedRe": "Re(i^2Xpp)=",
            "residual": "Residuum=", "ReXpp": "Re Xpp=", "ImXpp": "Im Xpp=",
            "Im": "Im ξ(½+it)=",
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
    check("dependency counts frozen", len(record.get("typeDeps", [])) == 74 and len(record.get("proofDeps", [])) == 148)
    check("standard axioms only", set(record.get("axioms", [])) == {"Classical.choice", "Quot.sound", "propext"}, record.get("axioms"))
    required = ["RHPhaseParity.A_derivative", "HasDerivAt.deriv", "Differentiable.deriv",
                "HasDerivAt.comp_ofReal", "HasDerivAt.mul_const", "hasDerivAt_id'", "HasDerivAt.comp",
                "RHPhaseParity.X_entire", "Complex.imCLM", "HasFDerivAt.comp_hasDerivAt",
                "Complex.mul_I_im", "HasDerivAt.neg", "Neg.neg", "Complex.re"]
    check("required proof dependencies present", all(x in record["proofDeps"] for x in required))
    forbidden = ["RHPhaseParity.A_second", "RHPhaseParity.laguerre_boundary",
                 "RHPhaseParity.laguerre_limit", "RiemannHypothesis", "RHPhaseParity.rh_of_P_region", "sorryAx"]
    check("forbidden/circular proof dependencies absent", all(x not in record["proofDeps"] for x in forbidden))
    source = (ROOT.parent / "beweise-repo/forschung/riemann/xi/XiPhase.lean").read_text(encoding="utf-8")
    target = """theorem A_second (t : ℝ) : HasDerivAt (deriv A) (-(deriv (deriv X) (t*I)).re) t := by
  rw [show deriv A = fun v : ℝ => -(deriv X (v*I)).im by
        funext v; exact (A_derivative v).deriv]
  have hv := ((hasDerivAt_id' (t:ℂ)).mul_const I).comp_ofReal
  have hd := (X_entire.deriv (t*I)).hasDerivAt.comp t hv
  simpa only [Function.comp_def, one_mul, imCLM_apply, mul_I_im] using!
    (imCLM.hasFDerivAt.comp_hasDerivAt t hd).neg"""
    check("exact target block in source", target in source)
    summary_path = ROOT / "data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/evidence-summary.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    check("formal evidence green but curation not presumed", summary.get("ok") is True and summary.get("status") == "FORMAL_VERIFIED_CURATION_PENDING")
    reference_path = ROOT / "data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/numerical-references.json"
    references = json.loads(reference_path.read_text(encoding="utf-8"))
    reference_script = ROOT / "scripts/reference_xi_phase_a_second.py"
    report["numericalReferenceSha256"] = sha_bytes(reference_path.read_bytes())
    check("versioned 60-dps numerical references", references.get("mpmathDps") == 60 and len(references.get("rows", [])) == 5
          and references.get("generatorSha256") == sha_bytes(reference_script.read_bytes()))
    curation_path = ROOT / "data/proof-atlas/curation/a_second-1c16dda788.json"
    curation = json.loads(curation_path.read_text(encoding="utf-8"))
    review_path = ROOT / "data/proof-atlas/review/xi-phase-a-second.md"
    review_text = review_path.read_text(encoding="utf-8")
    if curation.get("derivationVerified") is True:
        check("verified curation has final VALID review bound to page", curation.get("review", {}).get("status") == "verified"
              and "Verdict: VALID" in review_text and sha_bytes((ROOT / PAGE_REL).read_bytes()) in review_text)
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
        page.wait_for_timeout(4000)
        check("six individually authored steps", page.locator(".step").count() == 6, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("exact declaration name visible", NAME in body)
        check("elaborated type visible", "HasDerivAt (deriv RHPhaseParity.A)" in body and "deriv (deriv RHPhaseParity.X)" in body)
        check("no RH proof badge", "KEIN RH-BEWEIS" in body)
        check("badge distinguishes coordinator reproduction", "COORDINATOR-REPRODUKTION" in body and "FORMAL VERIFIZIERT" not in body)
        check("versioned reference rows rendered", page.locator("tr[id^='ref-row-']").count() == 5
              and all(row["displayA"] in body and row["displayAp"] in body and row["displayApp"] in body for row in references["rows"]))
        check("complete English section", page.locator("section#english[lang='en']").count() == 1 and "Complete derivation" in body)
        check("shared portal shell", page.locator("main[data-portal-shell='20261222.4']").count() == 1 and page.locator("nav.site-nav").count() == 1 and page.locator("footer.footer").count() == 1)
        check("Proofs navigation current", page.locator(".nav-links a[aria-current='page']").inner_text() == "Proofs")
        check("breadcrumb present", page.locator("nav.breadcrumbs").count() == 1 and "XiPhase.lean" in page.locator("nav.breadcrumbs").inner_text())
        lean_text = page.locator("#lean-proof").inner_text()
        check("original target block preserved on page", target in source and target in lean_text)
        check("dependency details complete", page.locator("details").count() >= 4 and "74 typeDeps" in body and "148 proofDeps" in body)
        check("no horizontal overflow desktop", page.evaluate("document.documentElement.scrollWidth<=document.documentElement.clientWidth"),
              page.evaluate("[document.documentElement.scrollWidth,document.documentElement.clientWidth]"))

        def check_t(t, preset=None, rel=1e-4):
            if preset is not None:
                page.locator(f"[data-preset='{preset}']").click()
            else:
                set_range(page, "#t", t)
            page.wait_for_timeout(700)
            got = values(page.locator("#calc").inner_text())
            ref = reference(t)
            report.setdefault("references", {})[str(t)] = ref
            check(f"t={t} displayed", close(got["t"], float(t), rel=0, absol=1e-9), got["t"])
            check(f"t={t} A matches mpmath", close(got["A"], ref["A"], rel=2e-5, absol=2e-8), {"browser": got["A"], "mpmath": ref["A"]})
            check(f"t={t} second central difference matches mpmath", close(got["d2A"], ref["App"], rel=rel, absol=1e-7), {"browser": got["d2A"], "mpmath": ref["App"]})
            check(f"t={t} minus Re X'' matches mpmath", close(got["minusReXpp"], ref["minusReXpp"], rel=rel, absol=1e-7), {"browser": got["minusReXpp"], "mpmath": ref["minusReXpp"]})
            check(f"t={t} Re(i^2 X'') sign identity numerical", close(got["rotatedRe"], ref["rotatedRe"], rel=rel, absol=1e-7), {"browser": got["rotatedRe"], "mpmath": ref["rotatedRe"]})
            check(f"t={t} browser second-derivative paths agree", close(got["d2A"], got["minusReXpp"], rel=rel, absol=1e-7), {"d2A": got["d2A"], "minusReXpp": got["minusReXpp"]})
            check(f"t={t} residual is small", abs(got["residual"]) < 2e-7, got["residual"])
            return got

        initial = check_t(5)
        check("default h is 1e-2", close(initial["h"], 1e-2, rel=0, absol=1e-15), initial["h"])
        check("h convergence table has five actual rows", page.locator("#h-rows tr").count() == 5, page.locator("#h-rows tr").count())
        check("h plot and complex plot rendered", bool(page.locator("#d2a-curve").get_attribute("d")) and bool(page.locator("#xpp-curve").get_attribute("d")) and page.locator("#w-arrow").get_attribute("x2") != "540")
        minus = check_t(-5, preset="-5")
        check("second derivative is numerically even at t=±5", close(initial["d2A"], minus["d2A"], rel=1e-4, absol=1e-7) and initial["d2A"] > 0 and minus["d2A"] > 0, {"plus": initial["d2A"], "minus": minus["d2A"]})
        zero = check_t(0, preset="0")
        check("t=0 second derivative is nonzero in reference and browser", zero["d2A"] < -1e-3 and zero["minusReXpp"] < -1e-3, zero)
        check_t(14.134725141734695, preset="14.134725141734695", rel=5e-4)
        check_t(21.022039638771552, preset="21.022039638771552", rel=5e-4)

        set_range(page, "#t", 5)
        set_range(page, "#logh", -1)
        page.wait_for_timeout(700)
        large_h = values(page.locator("#calc").inner_text())
        check("large h input updates actual value", close(large_h["h"], 1e-1, rel=0, absol=1e-12), large_h["h"])
        set_range(page, "#logh", -5)
        page.wait_for_timeout(700)
        small_h = values(page.locator("#calc").inner_text())
        check("small h input updates actual value", close(small_h["h"], 1e-5, rel=0, absol=1e-15), small_h["h"])
        check("h variation changes derivative estimate or residual", large_h["d2A"] != small_h["d2A"] or large_h["residual"] != small_h["residual"], {"large": large_h, "small": small_h})
        page.locator("#h-rows tr").nth(2).locator("button").click()
        page.wait_for_timeout(700)
        chosen = values(page.locator("#calc").inner_text())
        check("table h selection wires to laboratory", close(chosen["h"], 1e-3, rel=0, absol=1e-12), chosen["h"])

        page.locator("#reset").click()
        page.wait_for_timeout(200)
        check("player reset selects first step", "step-panel-0" in (page.locator(".step.active").get_attribute("id") or ""))
        page.locator("#next").click()
        page.wait_for_timeout(200)
        check("player next selects second step", "step-panel-1" in (page.locator(".step.active").get_attribute("id") or ""))
        set_range(page, "#step-slider", 5)
        page.wait_for_timeout(200)
        check("player direct step selection works", "step-panel-5" in (page.locator(".step.active").get_attribute("id") or ""), page.locator(".step.active").get_attribute("id"))
        page.locator("#prev").click()
        page.wait_for_timeout(200)
        check("player previous works", "step-panel-4" in (page.locator(".step.active").get_attribute("id") or ""))
        page.locator("#play").click()
        page.wait_for_timeout(200)
        check("player automatic playback toggles", "Pause" in page.locator("#play").inner_text() or "▶" not in page.locator("#play").inner_text(), page.locator("#play").inner_text())
        page.locator("#play").click()

        old_theme = page.locator("html").get_attribute("data-theme")
        page.locator("[data-theme-toggle]").first.click()
        page.wait_for_timeout(200)
        check("theme toggle changes state", page.locator("html").get_attribute("data-theme") != old_theme, {"before": old_theme, "after": page.locator("html").get_attribute("data-theme")})
        screenshot = out / "desktop.png"
        page.screenshot(path=str(screenshot), full_page=True)
        report["screenshots"].append(screenshot.name)
        page.set_viewport_size({"width": 390, "height": 844})
        page.wait_for_timeout(300)
        check("no horizontal overflow mobile", page.evaluate("document.documentElement.scrollWidth<=document.documentElement.clientWidth"),
              page.evaluate("[document.documentElement.scrollWidth,document.documentElement.clientWidth]"))
        toggle = page.locator(".menu-toggle")
        before = toggle.get_attribute("aria-expanded")
        toggle.click()
        page.wait_for_timeout(200)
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
