#!/usr/bin/env python3
"""Independent mathematics and Chromium QA for RH.ChebyshevRamp.A_ramp.

Usage: python3 scripts/qa_chebyshev_ramp_a_ramp_page.py BASE_URL OUT_DIR
Fixed X values and prime-power jump probes are evaluated against independent
50-dps mpmath calculations. Numerical agreement is not a proof of PNT,
Mertens' estimate, or RH. The report deliberately contains no timestamps so
that a repeat run on the same base URL can be compared byte-identically.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys
import urllib.parse
import urllib.request

from mpmath import euler, log, mp, mpf
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NAME = "RH.ChebyshevRamp.A_ramp"
UNIT = "a_ramp-6b7a7389f5"
PAGE_REL = "proofs/chebyshev-ramp-a-ramp.html"
PIN_REL = "data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl"
EV_REL = "data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722"
NUMBER = r"[+-−]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-−]?\d+)?"
X_VALUES = (
    "0.5", "1", "1.5", "2", "2.5", "3", "4", "5", "7", "8",
    "9", "10", "15.5", "20", "30", "50", "100", "200", "500",
)
JUMP_POINTS = (2, 3, 4, 5, 8, 9)
mp.dps = 50


def prime_power_base(n: int):
    if n < 2:
        return None
    d = 2
    while d * d <= n:
        if n % d == 0:
            while n % d == 0:
                n //= d
            return d if n == 1 else None
        d += 1
    return n


def von_mangoldt(n: int) -> mpf:
    p = prime_power_base(n)
    return log(mpf(p)) if p is not None else mpf(0)


def reference(x_str: str) -> dict:
    x = mpf(x_str)
    fl = int(mp.floor(x)) if x >= 1 else 0
    is_int = (x == int(x))
    psi = sum((von_mangoldt(n) for n in range(1, fl + 1)), mpf(0))
    a_val = sum((von_mangoldt(n) * (mpf(1) / n - mpf(1) / x) for n in range(1, fl + 1)), mpf(0))
    # Piecewise integral for A_ramp_eq_integral_psi (X >= 1).
    int_val = None
    if x >= 1:
        acc = mpf(0)
        tot = mpf(0)
        for k in range(1, fl + 1):
            acc += von_mangoldt(k)
            upper = min(mpf(k + 1), x)
            if upper > mpf(k):
                tot += acc * (mpf(1) / mpf(k) - mpf(1) / upper)
        int_val = tot
    c0 = -(mpf(1) + euler)
    deriv_a = (psi / (x ** 2)) if (x > 1 and not is_int) else None
    r_val = (a_val - log(x) - c0) if x > 0 else None
    deriv_r = ((psi - x) / (x ** 2)) if (x > 1 and not is_int) else None
    sum_lam_n = sum((von_mangoldt(n) / n for n in range(1, fl + 1)), mpf(0))
    return {
        "floorX": fl,
        "isInt": bool(is_int),
        "psi": float(psi),
        "aRamp": float(a_val),
        "integralPsi": float(int_val) if int_val is not None else None,
        "derivA": float(deriv_a) if deriv_a is not None else None,
        "rCheb": float(r_val) if r_val is not None else None,
        "derivR": float(deriv_r) if deriv_r is not None else None,
        "sumLamOverN": float(sum_lam_n),
        "psiOverX": float(psi / x) if x > 0 else None,
    }


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {
        "base": base,
        "unit": UNIT,
        "page": PAGE_REL,
        "qaScriptSha256": sha_bytes(Path(__file__).resolve().read_bytes()),
        "checks": [],
        "consoleErrors": [],
        "pageErrors": [],
        "responseErrors": [],
        "screenshots": [],
        "fixedInputs": {
            "xValues": list(X_VALUES),
            "jumpPoints": list(JUMP_POINTS),
            "mpmathDps": 50,
            "relTolerance": 1e-9,
            "absTolerance": 1e-10,
            "fitting": False,
        },
    }

    def check(name, condition, detail=""):
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)})

    def close(actual, wanted, rel=1e-9, absol=1e-10):
        return actual is not None and math.isclose(actual, wanted, rel_tol=rel, abs_tol=absol)

    def parse_num(text):
        match = re.search(NUMBER, text)
        return float(match.group(0).replace("−", "-")) if match else None

    def field(text, prefix):
        for line in text.splitlines():
            if line.startswith(prefix):
                val = line.split("=", 1)[1].strip()
                if val.startswith("—") or val.lower().startswith("n/a"):
                    return None
                return parse_num(val)
        return None

    def values(text):
        return {
            "X": field(text, "X="),
            "floorX": field(text, "floor(X)="),
            "psi": field(text, "psi_nat(X)="),
            "aRamp": field(text, "A_ramp(X)="),
            "integralPsi": field(text, "IntegralPsi="),
            "integralResidual": field(text, "IntegralResiduum="),
            "derivA": field(text, "A_ramp'(X)="),
            "rCheb": field(text, "R_cheb(c0,X)="),
            "derivR": field(text, "R_cheb'(c0,X)="),
            "sumLamOverN": field(text, "Sum(Lambda/n)="),
            "psiOverX": field(text, "psi(X)/X="),
        }

    def set_range(page, selector, value):
        page.locator(selector).evaluate(
            "(el,value)=>{el.value=String(value);el.dispatchEvent(new Event('input',{bubbles:true}));}",
            value,
        )

    pin_path = ROOT / PIN_REL
    pin_records = [json.loads(line) for line in pin_path.read_text(encoding="utf-8").splitlines() if line.startswith("{")]
    check("exactly one kernel pin record", len(pin_records) == 1, len(pin_records))
    record = pin_records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module and def kind", record.get("module") == "ChebyshevRamp" and record.get("kind") == "def")
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    check("dependency counts frozen", len(record.get("typeDeps", [])) == 1 and len(record.get("proofDeps", [])) == 35)
    check("standard axioms only", set(record.get("axioms", [])) == {"Classical.choice", "Quot.sound", "propext"}, record.get("axioms"))
    required = ["Finset.sum", "Finset.Icc", "Nat.floor", "ArithmeticFunction.vonMangoldt", "HMul.hMul", "HSub.hSub", "HDiv.hDiv"]
    check("required genuine dependencies present", all(x in record["proofDeps"] for x in required),
          [x for x in required if x not in record["proofDeps"]])
    forbidden = [
        NAME, "RH.ChebyshevRamp.R_cheb", "RH.ChebyshevRamp.A_ramp_eq_integral_psi",
        "RH.ChebyshevRamp.hasDerivAt_A_ramp_of_not_nat", "RH.ChebyshevRamp.hasDerivAt_R_cheb_of_not_nat",
        "RiemannHypothesis", "sorryAx",
    ]
    check("forbidden/circular proof dependencies absent", all(x not in record["proofDeps"] for x in forbidden))
    check("forbidden type dependencies absent", all(x not in record["typeDeps"] for x in forbidden))

    source_path = ROOT.parent / "beweise-repo/forschung/riemann/prim-inversion/ChebyshevRamp.lean"
    source = source_path.read_text(encoding="utf-8")
    target = "\n".join(source.splitlines()[27:30])
    check("exact target block in source", target.startswith("def A_ramp (X : ℝ) : ℝ :=") and target in source)

    summary_path = ROOT / EV_REL / "evidence-summary.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    check("formal evidence green but curation not presumed", summary.get("ok") is True and summary.get("status") == "FORMAL_VERIFIED_CURATION_PENDING")

    reference_path = ROOT / EV_REL / "numerical-references.json"
    references = json.loads(reference_path.read_text(encoding="utf-8"))
    reference_script = ROOT / "scripts/reference_chebyshev_ramp_a_ramp.py"
    report["numericalReferenceSha256"] = sha_bytes(reference_path.read_bytes())
    check(
        "versioned 60-dps numerical references",
        references.get("mpmathDps") == 60
        and len(references.get("rows", [])) == len(X_VALUES)
        and references.get("generatorSha256") == sha_bytes(reference_script.read_bytes())
        and references.get("fixedInputs", {}).get("fitting") is False
        and references.get("role") == "NUMERICAL_ILLUSTRATION_NOT_PROOF_NOT_FITTING",
    )
    check("fixed reference X values match QA", [row["X"] for row in references["rows"]] == list(X_VALUES))
    check("fixed jump points match QA", references.get("fixedInputs", {}).get("jumpPoints") == list(JUMP_POINTS))

    curation_path = ROOT / "data/proof-atlas/curation" / f"{UNIT}.json"
    review_dir = ROOT / "data/proof-atlas/review"
    if not curation_path.exists():
        check("no curation record yet (honest pre-curation state)", True, "curation pending, nothing claimed")
    else:
        curation = json.loads(curation_path.read_text(encoding="utf-8"))
        check("curation identity and page match", curation.get("id") == UNIT and curation.get("detailPage", {}).get("path") == PAGE_REL)
        if curation.get("derivationVerified") is True:
            page_sha = sha_bytes((ROOT / PAGE_REL).read_bytes())
            review_text = (review_dir / "chebyshev-ramp-a-ramp.md").read_text(encoding="utf-8")
            pending_text = (review_dir / "chebyshev-ramp-a-ramp-pending.md").read_text(encoding="utf-8")
            delta_path = review_dir / "chebyshev-ramp-a-ramp-delta.md"
            delta_text = delta_path.read_text(encoding="utf-8") if delta_path.is_file() else ""
            bound_text = review_text + "\n" + delta_text
            check(
                "verified curation has honest review chain bound to page",
                curation.get("review", {}).get("status") == "verified"
                and ("LOCAL_L0_PASS_DELTA_CONFIRMED" in delta_text or "Verdict: LOCAL_L0_PASS" in review_text)
                and "derivationVerified: true" in (delta_text if delta_text else review_text)
                and page_sha in bound_text
                and "Verdict: PENDING" in pending_text,
            )
        else:
            check(
                "pending curation does not claim verified review",
                curation.get("review", {}).get("status") == "pending"
                and curation.get("publicEvidence") is None
                and curation.get("derivationVerified") is False,
            )

    local_bytes = (ROOT / PAGE_REL).read_bytes()
    local_sha = sha_bytes(local_bytes)
    report["pageSha256"] = local_sha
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
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True,
            args=["--no-sandbox"],
        )
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        page.on("console", lambda msg: report["consoleErrors"].append({"type": msg.type, "text": msg.text}) if msg.type == "error" else None)
        page.on("pageerror", lambda error: report["pageErrors"].append(str(error)))
        page.on("response", lambda response: report["responseErrors"].append({"status": response.status, "url": response.url}) if response.status >= 400 else None)
        page.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(1500)

        check("six individually authored steps", page.locator(".step").count() == 6, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("exact declaration name visible", NAME in body)
        check("elaborated type visible", "Real → Real" in body)
        check("no RH proof badge", "KEIN RH-BEWEIS" in body)
        check("badge distinguishes coordinator reproduction", "COORDINATOR-REPRODUKTION" in body and "FORMAL VERIFIZIERT" not in body)
        check("versioned reference rows rendered", page.locator("tr[id^='ref-row-']").count() == len(X_VALUES))
        check("jump probe rows rendered", page.locator("tr[id^='jump-row-']").count() == len(JUMP_POINTS))
        for idx, ref_row in enumerate(references["rows"]):
            cell_text = page.locator(f"#ref-row-{idx} td").nth(5).inner_text().strip()
            if ref_row["integralResidual"] is None:
                check(f"static ref-row-{idx} integral residual omitted", cell_text == "—", cell_text)
            else:
                parsed_res = parse_num(cell_text)
                wanted_res = float(ref_row["integralResidual"])
                check(f"static ref-row-{idx} integral residual matches exponent",
                      parsed_res is not None and abs(parsed_res) < 1e-55 and math.isclose(parsed_res, wanted_res, rel_tol=1e-2, abs_tol=1e-65),
                      {"cell": cell_text, "wanted": ref_row["integralResidual"]})
        for idx, jrow in enumerate(references["jumpProbes"]):
            tds = [page.locator(f"#jump-row-{idx} td").nth(c).inner_text().strip() for c in range(6)]
            a_cell, d_cell, s_cell, r_cell = parse_num(tds[2]), parse_num(tds[3]), parse_num(tds[4]), parse_num(tds[5])
            check(f"static jump-row-{idx} rounded values match",
                  a_cell is not None and math.isclose(a_cell, float(jrow["aAtN"]), rel_tol=1e-8, abs_tol=1e-9)
                  and d_cell is not None and math.isclose(d_cell, float(jrow["continuityMaxDiff"]), rel_tol=1e-3, abs_tol=1e-9)
                  and s_cell is not None and math.isclose(s_cell, float(jrow["slopeJump"]), rel_tol=1e-8, abs_tol=1e-9),
                  tds)
            check(f"static jump-row-{idx} residual matches exponent",
                  r_cell is not None and abs(r_cell) < 1e-55 and math.isclose(r_cell, float(jrow["slopeJumpResidual"]), rel_tol=1e-2, abs_tol=1e-65),
                  {"cell": tds[5], "wanted": jrow["slopeJumpResidual"]})
        check("complete English section", page.locator("section#english[lang='en']").count() == 1 and "Complete derivation" in body)
        check("shared portal shell", page.locator("main[data-portal-shell='20261222.4']").count() == 1
              and page.locator("nav.site-nav").count() == 1 and page.locator("footer.footer").count() == 1)
        check("Proofs navigation current", page.locator(".nav-links a[aria-current='page']").inner_text() == "Proofs")
        check("breadcrumb present", page.locator("nav.breadcrumbs").count() == 1 and "ChebyshevRamp.lean" in page.locator("nav.breadcrumbs").inner_text())
        lean_text = page.locator("#lean-proof").inner_text()
        check("original target block preserved on page", target in lean_text)
        check("dependency details complete", page.locator("details").count() >= 4 and "1 typeDep" in body and "35 proofDeps" in body)
        check("no horizontal overflow desktop", page.evaluate("document.documentElement.scrollWidth<=document.documentElement.clientWidth"))

        initial = values(page.locator("#calc").inner_text())
        check("default X is 30", close(initial["X"], 30.0, rel=0, absol=1e-12), initial["X"])

        # Check every reference table button against independent 50-dps mpmath.
        for idx, x_str in enumerate(X_VALUES):
            btn = page.locator(f"#x-rows button[data-x='{x_str}']")
            btn.click()
            page.wait_for_timeout(120)
            got = values(page.locator("#calc").inner_text())
            ref = reference(x_str)
            label = f"X={x_str}"
            check(label + " X displayed", close(got["X"], float(x_str), rel=0, absol=1e-12), got["X"])
            check(label + " floor matches", got["floorX"] == float(ref["floorX"]), got["floorX"])
            check(label + " psi matches mpmath", close(got["psi"], ref["psi"]), {"b": got["psi"], "m": ref["psi"]})
            check(label + " A_ramp matches mpmath", close(got["aRamp"], ref["aRamp"]), {"b": got["aRamp"], "m": ref["aRamp"]})
            if x_str == "0.5":
                vis_ok = all(
                    page.locator(sel).get_attribute("visibility") == "hidden"
                    for sel in ("#x-marker-a", "#a-point", "#x-marker-r", "#r-point")
                )
                check("X=0.5 hides plot markers outside [1, xMax]", vis_ok)
            if ref["integralPsi"] is not None:
                check(label + " integral matches mpmath", close(got["integralPsi"], ref["integralPsi"]))
                check(label + " integral residual tiny", got["integralResidual"] is not None and abs(got["integralResidual"]) < 1e-12, got["integralResidual"])
            else:
                check(label + " integral omitted for X<1", got["integralPsi"] is None, got["integralPsi"])
            if ref["derivA"] is not None:
                check(label + " derivA matches mpmath", close(got["derivA"], ref["derivA"]))
                check(label + " derivR matches mpmath", close(got["derivR"], ref["derivR"]))
            else:
                check(label + " derivA withheld at integer/boundary", got["derivA"] is None, got["derivA"])
            check(label + " R_cheb matches mpmath", close(got["rCheb"], ref["rCheb"]))
            check(label + " harmonic sum matches mpmath", close(got["sumLamOverN"], ref["sumLamOverN"]))

        # Verify preset buttons and slider interaction.
        for preset_x in ("1", "2", "3", "10", "50", "100"):
            page.locator(f".controls button[data-x='{preset_x}']").click()
            page.wait_for_timeout(80)
            got = values(page.locator("#calc").inner_text())
            ref = reference(preset_x)
            check(f"preset X={preset_x} matches", close(got["X"], float(preset_x), rel=0, absol=1e-12) and close(got["aRamp"], ref["aRamp"]))

        set_range(page, "#x-slider", 12.5)
        page.wait_for_timeout(100)
        sval = values(page.locator("#calc").inner_text())
        sref = reference("12.5")
        check("slider X=12.5 matches mpmath", close(sval["X"], 12.5, rel=0, absol=1e-12) and close(sval["aRamp"], sref["aRamp"]) and close(sval["derivA"], sref["derivA"]))

        # Exact closed-form sanity checks from ConstructionChecks.
        page.locator(".controls button[data-x='3']").click()
        page.wait_for_timeout(80)
        a3 = values(page.locator("#calc").inner_text())["aRamp"]
        check("exact A_ramp(3)=log(2)/6", close(a3, math.log(2) / 6, rel=1e-12, absol=1e-12), a3)
        page.locator(".controls button[data-x='2']").click()
        page.wait_for_timeout(80)
        a2 = values(page.locator("#calc").inner_text())["aRamp"]
        check("exact A_ramp(2)=0", a2 is not None and abs(a2) < 1e-15, a2)

        # Proof player navigation.
        page.locator("#next").click()
        page.wait_for_timeout(120)
        check("player advances to step 2/6", "2/6" in page.locator("#step-count").inner_text())
        page.locator("#prev").click()
        page.wait_for_timeout(120)
        check("player returns to step 1/6", "1/6" in page.locator("#step-count").inner_text())
        page.locator("#step-slider").evaluate("(el)=>{el.value='5';el.dispatchEvent(new Event('input',{bubbles:true}));}")
        page.wait_for_timeout(120)
        check("player jumps to step 6/6", "6/6" in page.locator("#step-count").inner_text())

        # SVG plot populated.
        check("SVG ramp curve populated", len(page.locator("#a-curve").get_attribute("d") or "") > 40)
        check("SVG residual curve populated", len(page.locator("#r-curve").get_attribute("d") or "") > 40)

        # Screenshot desktop (reset to X=30).
        page.locator(".controls button[data-x='30']").click()
        page.wait_for_timeout(150)
        page.screenshot(path=str(out / "desktop.png"), full_page=True)
        report["screenshots"].append("desktop.png")

        # Theme toggle round-trip.
        bg_light = page.evaluate("getComputedStyle(document.body).backgroundColor")
        page.locator("[data-theme-toggle]").click()
        page.wait_for_timeout(150)
        bg_dark = page.evaluate("getComputedStyle(document.body).backgroundColor")
        page.locator("[data-theme-toggle]").click()
        page.wait_for_timeout(150)
        bg_back = page.evaluate("getComputedStyle(document.body).backgroundColor")
        check("theme toggle changes background and restores", bg_light != bg_dark and bg_light == bg_back,
              {"light": bg_light, "dark": bg_dark, "back": bg_back})

        # Mobile viewport.
        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        mobile.on("console", lambda msg: report["consoleErrors"].append({"type": "mobile:" + msg.type, "text": msg.text}) if msg.type == "error" else None)
        mobile.on("pageerror", lambda error: report["pageErrors"].append("mobile:" + str(error)))
        mobile.on("response", lambda response: report["responseErrors"].append({"status": response.status, "url": response.url}) if response.status >= 400 else None)
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1000)
        check("no horizontal overflow mobile", mobile.evaluate("document.documentElement.scrollWidth<=document.documentElement.clientWidth"),
              mobile.evaluate("[document.documentElement.scrollWidth,document.documentElement.clientWidth]"))
        mobile.screenshot(path=str(out / "mobile.png"), full_page=True)
        report["screenshots"].append("mobile.png")
        browser.close()

    check("no console errors", not report["consoleErrors"], report["consoleErrors"])
    check("no page errors", not report["pageErrors"], report["pageErrors"])
    check("no response errors", not report["responseErrors"], report["responseErrors"])
    report["passed"] = sum(1 for c in report["checks"] if c["ok"])
    report["total"] = len(report["checks"])
    report["ok"] = all(c["ok"] for c in report["checks"])
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"PAGE QA {'OK' if report['ok'] else 'FAILED'} {report['passed']}/{report['total']} report={out / 'report.json'}")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
