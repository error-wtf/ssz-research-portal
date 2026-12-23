#!/usr/bin/env python3
"""Independent mathematics and Chromium QA for RHPhaseParity.laguerre_boundary.

Usage: python3 scripts/qa_xi_phase_laguerre_boundary_page.py BASE_URL OUT_DIR
Fixed t values and h presets are evaluated against independent 50-dps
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
NAME = "RHPhaseParity.laguerre_boundary"
UNIT = "laguerre_boundary-476ac6558f"
PAGE_REL = "proofs/xi-phase-laguerre-boundary.html"
PIN_REL = "data/proof-atlas/kernel-exports/xi_phase_laguerre_boundary.jsonl"
EV_REL = "data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"
T_VALUES = ("0", "1", "-2.5", "14.134725141734695", "30")
H = mpf("1e-3")
mp.dps = 50


def xi(s):
    return s * (s - 1) / 2 * pi ** (-s / 2) * gamma(s / 2) * zeta(s)


def X(z):
    return xi(mpf(1) / 2 + z)


def reference(t):
    """A, A', A'', target, P_derivative-form and central quotient at h=1e-3."""
    point = mpc(0, 1) * mpf(t)
    Xv = X(point)
    Xp = diff(lambda u: X(point + u), mpf(0))
    Xpp = diff(lambda u: X(point + u), mpf(0), 2)
    A = Xv.real
    A1 = -Xp.imag
    A2 = -Xpp.real
    target = A1 ** 2 - A * A2
    pform = (Xpp * Xv.conjugate()).real + abs(Xp) ** 2

    def P(x):
        p = mpf(x) + mpc(0, 1) * mpf(t)
        v = X(p)
        vp = diff(lambda u: X(p + u), mpf(0))
        return (vp * v.conjugate()).real

    central = (P(H) - P(-H)) / (2 * H)
    return {"A": float(A), "A1": float(A1), "A2": float(A2), "target": float(target),
            "pform": float(pform), "central": float(central),
            "imX": float(Xv.imag), "reXp": float(Xp.real)}


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"base": base, "unit": UNIT, "page": PAGE_REL, "checks": [],
              "consoleErrors": [], "pageErrors": [], "responseErrors": [], "screenshots": [],
              "fixedInputs": {"tValues": list(T_VALUES), "hPresets": [1e-1, 1e-2, 1e-3, 1e-4, 1e-5],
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
            "t": "t=", "h": "h=", "A": "A(t)=", "A1": "A1(t)=", "A2": "A2(t)=",
            "A1sq": "A1^2=", "mA2": "-A*A2=", "target": "Target=",
            "central": "ZentralerQuotient=", "residual": "Residuum=",
            "pform": "PDerivativeForm=", "pformResidual": "PFormResiduum=",
            "imX": "ImXAxis=", "reXp": "ReXpAxis=",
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
    check("dependency counts frozen", len(record.get("typeDeps", [])) == 76 and len(record.get("proofDeps", [])) == 219)
    check("standard axioms only", set(record.get("axioms", [])) == {"Classical.choice", "Quot.sound", "propext"}, record.get("axioms"))
    required = ["RHPhaseParity.P_derivative", "RHPhaseParity.A_derivative", "RHPhaseParity.A_second",
                "RHPhaseParity.A_real", "RHPhaseParity.X_deriv_axis", "Complex.sq_norm",
                "Complex.normSq_apply", "Complex.mul_re", "Complex.conj_re", "Complex.conj_im",
                "Complex.ofReal_zero", "Complex.ofReal_im", "zero_add"]
    check("required axis dependencies present", all(x in record["proofDeps"] for x in required))
    forbidden = [NAME, "RHPhaseParity.laguerre_limit", "RiemannHypothesis",
                 "RHPhaseParity.RiemannHypothesis", "RHPhaseParity.rh_of_P_region", "sorryAx"]
    check("forbidden/circular proof dependencies absent", all(x not in record["proofDeps"] for x in forbidden))
    check("forbidden type dependencies absent", all(x not in record["typeDeps"] for x in [NAME, "RiemannHypothesis", "sorryAx"]))
    source_path = ROOT.parent / "beweise-repo/forschung/riemann/xi/XiPhase.lean"
    source = source_path.read_text(encoding="utf-8")
    target = "\n".join(source.splitlines()[84:92])
    check("exact target block in source", target.startswith("theorem laguerre_boundary (t : ℝ) :") and target in source)
    summary_path = ROOT / EV_REL / "evidence-summary.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    check("formal evidence green but curation not presumed", summary.get("ok") is True and summary.get("status") == "FORMAL_VERIFIED_CURATION_PENDING")
    reference_path = ROOT / EV_REL / "numerical-references.json"
    references = json.loads(reference_path.read_text(encoding="utf-8"))
    reference_script = ROOT / "scripts/reference_xi_phase_laguerre_boundary.py"
    report["numericalReferenceSha256"] = sha_bytes(reference_path.read_bytes())
    check("versioned 60-dps numerical references", references.get("mpmathDps") == 60 and len(references.get("rows", [])) == 5
          and references.get("generatorSha256") == sha_bytes(reference_script.read_bytes())
          and references.get("fixedInputs", {}).get("fitting") is False)
    check("fixed reference t values match QA", [row["t"] for row in references["rows"]] == list(T_VALUES))
    curation_path = ROOT / "data/proof-atlas/curation" / f"{UNIT}.json"
    curation = json.loads(curation_path.read_text(encoding="utf-8"))
    review_dir = ROOT / "data/proof-atlas/review"
    review_text = (review_dir / "xi-phase-laguerre-boundary.md").read_text(encoding="utf-8")
    check("curation identity and page match", curation.get("id") == UNIT and curation.get("detailPage", {}).get("path") == PAGE_REL)
    if curation.get("derivationVerified") is True:
        page_sha = sha_bytes((ROOT / PAGE_REL).read_bytes())
        delta_text = (review_dir / "xi-phase-laguerre-boundary-delta.md").read_text(encoding="utf-8")
        pending_text = (review_dir / "xi-phase-laguerre-boundary-pending.md").read_text(encoding="utf-8")
        check("verified curation has honest review chain bound to page",
              curation.get("review", {}).get("status") == "verified"
              and "Verdict: LOCAL_L0_PASS" in review_text and "derivationVerified: true" in review_text
              and "derivationVerified: true" in delta_text and page_sha in delta_text
              and "Verdict: PENDING" in pending_text)
    else:
        check("pending curation does not claim verified review", curation.get("review", {}).get("status") == "pending"
              and curation.get("publicEvidence") is None and curation.get("derivationVerified") is False)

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
        check("elaborated type visible", "HasDerivAt" in body and "deriv (deriv RHPhaseParity.A)" in body)
        check("no RH proof badge", "KEIN RH-BEWEIS" in body)
        check("badge distinguishes coordinator reproduction", "COORDINATOR-REPRODUKTION" in body and "FORMAL VERIFIZIERT" not in body)
        check("versioned reference rows rendered", page.locator("tr[id^='ref-row-']").count() == 5
              and all(row["displayA"] in body and row["displayTarget"] in body and row["displayCentral"] in body for row in references["rows"]))
        check("complete English section", page.locator("section#english[lang='en']").count() == 1 and "Complete derivation" in body)
        check("shared portal shell", page.locator("main[data-portal-shell='20261222.4']").count() == 1
              and page.locator("nav.site-nav").count() == 1 and page.locator("footer.footer").count() == 1)
        check("Proofs navigation current", page.locator(".nav-links a[aria-current='page']").inner_text() == "Proofs")
        check("breadcrumb present", page.locator("nav.breadcrumbs").count() == 1 and "XiPhase.lean" in page.locator("nav.breadcrumbs").inner_text())
        lean_text = page.locator("#lean-proof").inner_text()
        check("original target block preserved on page", target in lean_text)
        check("dependency details complete", page.locator("details").count() >= 4 and "76 typeDeps" in body and "219 proofDeps" in body)
        check("no horizontal overflow desktop", page.evaluate("document.documentElement.scrollWidth<=document.documentElement.clientWidth"),
              page.evaluate("[document.documentElement.scrollWidth,document.documentElement.clientWidth]"))

        def check_point(t, preset=False):
            if preset:
                page.locator(f"[data-t='{t}']").click()
            else:
                set_range(page, "#t", t)
            set_range(page, "#logh", -3)
            page.wait_for_timeout(1800)
            got = values(page.locator("#calc").inner_text())
            ref = reference(t)
            report.setdefault("references", {})[str(t)] = {key: str(value) for key, value in ref.items()}
            label = f"t={t}"
            check(label + " t displayed", close(got["t"], float(t), rel=0, absol=1e-9), got["t"])
            check(label + " A matches mpmath", close(got["A"], ref["A"]), {"browser": got["A"], "mpmath": ref["A"]})
            check(label + " A1 matches mpmath", close(got["A1"], ref["A1"], rel=5e-3, absol=1e-6), {"browser": got["A1"], "mpmath": ref["A1"]})
            check(label + " A2 matches mpmath", close(got["A2"], ref["A2"], rel=5e-3, absol=1e-6), {"browser": got["A2"], "mpmath": ref["A2"]})
            check(label + " target matches mpmath", close(got["target"], ref["target"], rel=5e-3, absol=1e-6), {"browser": got["target"], "mpmath": ref["target"]})
            check(label + " A1^2 plus -A*A2 equals target", close(got["A1sq"] + got["mA2"], got["target"], rel=1e-6, absol=1e-9),
                  {"A1sq": got["A1sq"], "mA2": got["mA2"], "target": got["target"]})
            check(label + " central quotient matches mpmath", close(got["central"], ref["central"], rel=5e-3, absol=1e-6), {"browser": got["central"], "mpmath": ref["central"]})
            check(label + " P_derivative form matches mpmath", close(got["pform"], ref["pform"], rel=5e-3, absol=1e-6), {"browser": got["pform"], "mpmath": ref["pform"]})
            check(label + " browser paths agree", close(got["central"], got["target"], rel=5e-3, absol=1e-6), {"central": got["central"], "target": got["target"]})
            check(label + " residual is small", abs(got["residual"]) < 1e-6, got["residual"])
            check(label + " form residual is small", abs(got["pformResidual"]) < 1e-6, got["pformResidual"])
            return got

        zero = check_point("0")
        check("default h is 1e-3", close(zero["h"], 1e-3, rel=0, absol=1e-15), zero["h"])
        check("h convergence table has five actual rows", page.locator("#h-rows tr").count() == 5)
        check("h plot and complex plot rendered", bool(page.locator("#central-curve").get_attribute("d"))
              and page.locator("#xp-arrow").get_attribute("x2") != "360")
        check("A1(0) is numerically near zero (A even in t)", abs(zero["A1"]) < 1e-6, zero["A1"])
        one = check_point("1", preset=True)
        minus = check_point("-2.5", preset=True)
        check("target is numerically even in t at 1 vs -1 not claimed; distinct t give distinct values",
              one["target"] != minus["target"], {"t1": one["target"], "tm25": minus["target"]})
        near_zero = check_point("14.134725141734695", preset=True)
        check("zero-ordinate preset is numerical only: |A| tiny and target dominated by A1^2",
              abs(near_zero["A"]) < 1e-5 and close(near_zero["target"], near_zero["A1sq"], rel=5e-3, absol=1e-9), near_zero)
        check_point("30", preset=True)

        set_range(page, "#t", 0)
        set_range(page, "#logh", -1)
        page.wait_for_timeout(1500)
        large_h = values(page.locator("#calc").inner_text())
        check("large h input updates actual value", close(large_h["h"], 1e-1, rel=0, absol=1e-12), large_h["h"])
        set_range(page, "#logh", -5)
        page.wait_for_timeout(1500)
        small_h = values(page.locator("#calc").inner_text())
        check("small h input updates actual value", close(small_h["h"], 1e-5, rel=0, absol=1e-15), small_h["h"])
        check("h variation changes central quotient or residual", large_h["central"] != small_h["central"] or large_h["residual"] != small_h["residual"], {"large": large_h, "small": small_h})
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
