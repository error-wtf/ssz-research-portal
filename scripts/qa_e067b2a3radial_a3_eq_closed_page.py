#!/usr/bin/env python3
"""Browser and independent mathematics checks for the E067B2A3Radial.a3_eq_closed page.

Usage: python3 scripts/qa_e067b2a3radial_a3_eq_closed_page.py BASE_URL OUT_DIR
BASE_URL is the portal base (for example http://127.0.0.1:46065 or the public
https://error-wtf.github.io/ssz-research-portal), not the full proof URL.

References are computed independently (exact rational arithmetic with
Fraction): the lab mathematics — profiles f(r)=(r+a)^2, h(r)=(r+c)^2,
phi(r)=r^2+e*r, p(r)=g*r, slots F=2-phi, q=sqrt(f*h)=|(r+a)(r+c)|,
a1=-r^2*q/2, a4=F*q/2, a3=-p*a1/2-r*a4 (LEFT side from the definition
chain), a3closed=q*(p*r^2/4-r*F/2) (RIGHT side, closed form), and the ring
normal form in atoms P=p_r, Q=q_r, F=F_r, R=r with monomials P*R^2*Q
(coefficient 1/4) and R*F*Q (coefficient -1/2) on both sides — is
re-implemented from the Lean definitions, not imported from the page JS.
Static checks verify the kernel record (kind='theorem'!), the curation
record hashes, the byte-exact embedded Lean source and the absence of soft
hyphens / absolute local paths / cyrillic / CJK characters.

Kernel-kind note: a3_eq_closed is a theorem, so it elaborates as thmInfo and
the kernel export reports kind='theorem' (unlike noncomputable defs, which
stay kind='def').
"""

import hashlib
import html
import json
import math
import os
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NAME = "E067B2A3Radial.a3_eq_closed"
MODULE = "E067B2A3Radial"
PAGE_REL = "proofs/e067b2a3radial-a3-eq-closed.html"
SOURCE_REL = "eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean"
SOURCE_SHA = "5be7d44901c9600fb618d82db33d3a0d10c0b88c0556219e9fd56775b1a1e5f7"
CURATION_REL = "data/proof-atlas/curation/a3_eq_closed-763adf6b54.json"
RECORD_REL = "data/proof-atlas/kernel-exports/e067b2a3radial_a3_eq_closed.jsonl"
EVID_REL = "data/proof-atlas/evidence/a3_eq_closed_radial_replay_b5b44c4"
NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def ref_compute(a, c, e, g, r):
    """Independent reference from the Lean definitions (exact rational arithmetic).

    Profiles: f=(r+a)^2, h=(r+c)^2, phi=r^2+e*r, p=g*r. Slots: F=2-phi,
    q=|(r+a)(r+c)| (exact, f*h is a perfect square), a1=-r^2*q/2, a4=F*q/2.
    LEFT side from the definition chain: term1=-p*a1/2, term2=-r*a4,
    left=term1+term2. RIGHT side (closed form): right=q*(p*r^2/4-r*F/2).
    Ring normal form in atoms P=p, Q=q, F=F, R=r: left monomials
    m1l=-P*(-(R^2*Q)/2)/2, m2l=-R*(F*Q/2); right monomials
    m1r=Q*(P*R^2/4), m2r=Q*(-R*F/2); normL=m1l+m2l, normR=m1r+m2r.
    """
    a, c, e, g, r = Fr(a), Fr(c), Fr(e), Fr(g), Fr(r)
    f = (r + a) ** 2
    h = (r + c) ** 2
    q = abs((r + a) * (r + c))
    assert q * q == f * h
    phi = r * r + e * r
    F = 2 - phi
    p = g * r
    a1 = -(r * r) * q / 2
    a4 = F * q / 2
    term1 = -p * a1 / 2
    term2 = -r * a4
    left = term1 + term2
    right = q * (p * r * r / 4 - r * F / 2)
    P, Q, Fv, R = p, q, F, r
    m1l = -P * (-(R * R * Q) / 2) / 2
    m2l = -R * (Fv * Q / 2)
    m1r = Q * (P * R * R / 4)
    m2r = Q * (-R * Fv / 2)
    return {"f": f, "h": h, "q": q, "phi": phi, "F": F, "p": p, "a1": a1, "a4": a4,
            "term1": term1, "term2": term2, "left": left, "right": right,
            "resid": left - right, "m1l": m1l, "m2l": m2l, "m1r": m1r, "m2r": m2r,
            "normL": m1l + m2l, "normR": m1r + m2r,
            "denom1": P * R * R * Q, "denom2": R * Fv * Q}


def main():
    base = sys.argv[1].rstrip("/")
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report = {"base": base, "checks": [], "consoleErrors": [], "pageErrors": [],
              "responseErrors": [], "screenshots": []}

    def _write_report():
        report["ok"] = (all(item["ok"] for item in report["checks"])
                        and not report["consoleErrors"] and not report["pageErrors"]
                        and not report["responseErrors"])
        (out / "report.json").write_text(
            json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    def check(name, condition, detail=""):
        report["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)})
        if not condition:
            report["failure"] = name
            _write_report()
            raise AssertionError(f"{name}: {detail}")

    def close(actual, wanted, rel=1e-9, absol=1e-12):
        return actual is not None and math.isclose(actual, float(wanted), rel_tol=rel, abs_tol=absol)

    def wire(page, label):
        page.on("console", lambda msg: report["consoleErrors"].append(
            {"page": label, "type": msg.type, "text": msg.text}) if msg.type == "error" else None)
        page.on("pageerror", lambda error: report["pageErrors"].append({"page": label, "text": str(error)}))
        page.on("response", lambda response: report["responseErrors"].append(
            {"page": label, "status": response.status, "url": response.url}) if response.status >= 400 else None)

    def set_range(page, selector, value):
        page.locator(selector).evaluate(
            "(el,value)=>{el.value=String(value);el.dispatchEvent(new Event('input',{bubbles:true}));}", value
        )

    def num_after(text, marker):
        idx = text.find(marker)
        if idx < 0:
            return None
        m = re.search(NUMBER, text[idx + len(marker):])
        return float(m.group(0)) if m else None

    # ---------- static checks (no browser) ----------
    source_path = ROOT.parent / "beweise-repo" / SOURCE_REL
    source = source_path.read_text(encoding="utf-8")
    check("source sha256 matches queue pin", sha(source_path) == SOURCE_SHA, sha(source_path))
    check("source has 59 lines", len(source.splitlines()) == 59, len(source.splitlines()))

    record_path = ROOT / RECORD_REL
    record_txt = record_path.read_text(encoding="utf-8")
    records = [json.loads(l) for l in record_txt.splitlines() if l.startswith("{")]
    check("exactly one declaration kernel record", len(records) == 1, len(records))
    record = records[0]
    check("exact public kernel name", record.get("name") == NAME, record.get("name"))
    check("exact module", record.get("module") == MODULE, record.get("module"))
    check("kernel kind is theorem (thmInfo elaboration)",
          record.get("kind") == "theorem", record.get("kind"))
    elab = record.get("elaboratedType") or ""
    check("elaborated type starts with the four profile binders",
          elab.startswith("∀ (f h p φ : Real → Real)"), elab[:80])
    check("elaborated type contains the closed form",
          "E067B2A3Radial.a3 f h p φ" in elab and "E067B2A3Radial.q f h r" in elab
          and "E067B2A3Radial.F φ r" in elab, elab[:120])
    check("standard axioms only", set(record.get("axioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
          record.get("axioms"))
    check("public non-internal record", record.get("isPrivate") is False and record.get("isInternal") is False)
    proof_deps = record.get("proofDeps") or []
    check("proof deps contain funext/a3/a1/a4/q/F",
          all(x in proof_deps for x in ["funext", "E067B2A3Radial.a3", "E067B2A3Radial.a1",
                                         "E067B2A3Radial.a4", "E067B2A3Radial.q", "E067B2A3Radial.F"]),
          len(proof_deps))
    check("proof deps contain ring machinery",
          any(d.startswith("Mathlib.Tactic.Ring") for d in proof_deps), len(proof_deps))

    curation = json.loads((ROOT / CURATION_REL).read_text(encoding="utf-8"))
    check("curation id and fullName", curation.get("id") == "a3_eq_closed-763adf6b54"
          and curation.get("fullName") == NAME, curation.get("id"))
    check("curation sourceHash prefix", curation.get("sourceHash") == "5be7d44901c9600f"
          and curation.get("fullSourceSha256") == SOURCE_SHA, curation.get("sourceHash"))
    check("curation sourceCommit is b5b44c4",
          curation.get("sourceCommit") == "b5b44c41028742449ac9ce5bdf80b3219718f2b6",
          curation.get("sourceCommit"))
    ke = curation.get("kernelEvidence") or {}
    check("curation kernelEvidence sha matches file",
          ke.get("sha256") == sha(ROOT / ke.get("path", "")), ke.get("sha256"))
    check("curation fullExport sha matches file",
          ke.get("fullExportSha256") == sha(ROOT / ke.get("fullExportPath", "")), ke.get("fullExportSha256"))
    check("curation kernelKindNote present (ehrliche theorem-Annotation)",
          isinstance(ke.get("kernelKindNote"), str) and "theorem" in ke["kernelKindNote"])
    re_ = curation.get("replayEvidence") or {}
    check("curation replayEvidence sha matches file",
          re_.get("sha256") == sha(ROOT / re_.get("path", "")), re_.get("sha256"))
    sre = re_.get("strictReplayExcerpt") or {}
    check("curation strictReplayExcerpt sha matches file",
          sre.get("sha256") == sha(ROOT / sre.get("path", "")), sre.get("sha256"))
    ker = curation.get("kernelExportReceipt") or {}
    check("curation kernelExportReceipt sha matches file",
          ker.get("sha256") == sha(ROOT / ker.get("path", "")), ker.get("sha256"))
    for key, anchor in [("detailPage", "theorem-detail"), ("proofPlayer", "proof-player"),
                        ("visualization", "visualization")]:
        entry = curation.get(key) or {}
        check(f"curation {key} path and anchor",
              entry.get("path") == PAGE_REL and entry.get("anchor") == anchor, entry)
    check("curation derivation is a nonempty list of strings",
          isinstance(curation.get("derivation"), list) and len(curation["derivation"]) >= 5
          and all(isinstance(s, str) and s for s in curation["derivation"]),
          len(curation.get("derivation") or []))
    check("curation explanation present", isinstance(curation.get("explanation"), str)
          and len(curation["explanation"]) > 500)
    check("curation scopeNote present", isinstance(curation.get("scopeNote"), str)
          and len(curation["scopeNote"]) > 300)
    check("curation derivationVerified true", curation.get("derivationVerified") is True)
    check("curation publicEvidence still null pre-deployment", curation.get("publicEvidence") is None)
    rev = curation.get("review") or {}
    check("curation review.evidence target exists",
          rev.get("evidence") and (ROOT / rev["evidence"]).is_file(), rev.get("evidence"))

    page_path = ROOT / PAGE_REL
    page_text = page_path.read_text(encoding="utf-8")
    check("no soft hyphens in page", "\u00ad" not in page_text)
    check("no absolute local paths in page", not re.search(r"/[h]ome/|/[t]mp/|/[r]oot/", page_text))
    check("no cyrillic characters in page",
          not re.search("[\u0400-\u04ff]", page_text))
    check("no CJK/hangul characters in page",
          not re.search("[\u3040-\u30ff\u4e00-\u9fff\uac00-\ud7af]", page_text))
    check("no soft hyphens in curation", "\u00ad" not in json.dumps(curation, ensure_ascii=False))
    check("no absolute local paths in curation",
          not re.search(r"/[h]ome/|/[t]mp/|/[r]oot/", json.dumps(curation)))
    m = re.search(r'<pre id="lean-proof">(.*?)</pre>', page_text, re.DOTALL)
    check("lean-proof block present", m is not None)
    embedded = html.unescape(m.group(1))
    check("embedded Lean source byte-exact", embedded == source,
          {"embedded_len": len(embedded), "source_len": len(source)})
    for anchor in ['id="theorem-detail"', 'id="definition-panel"', 'id="visualization"',
                   'id="explorer-panel"', 'id="expansion-panel"',
                   'id="proof-player"', 'id="lean-proof"', 'id="review-status"',
                   'id="slot-calc"', 'id="expansion-calc"', 'id="sync-note"']:
        check("anchor present: " + anchor, anchor in page_text)
    check("review link present", "../data/proof-atlas/review/e067b2a3radial-a3-eq-closed.md" in page_text)
    check("sister page links present",
          'href="e067b2a3radial-a1.html"' in page_text and 'href="e067b2a3radial-a3.html"' in page_text)
    check("TotDeriv kinship links present",
          'href="totderiv-a3-eq-closed-3195a7bc.html"' in page_text
          and 'href="totderiv-a3-eq-closed.html"' in page_text)
    check("three individually authored steps", page_text.count('<article class="step') == 3,
          page_text.count('<article class="step'))
    snippets = [
        "theorem a3_eq_closed (f h p φ : ℝ → ℝ) : a3 f h p φ =",
        "(fun r => q f h r * (p r * r ^ 2 / 4 - r * F φ r / 2)) := by",
        "funext r",
        "unfold a3 a1 a4",
        "ring",
        "noncomputable def a3 (f h p φ : ℝ → ℝ) (r : ℝ) : ℝ :=",
        "-p r * a1 f h r / 2 - r * a4 f h φ r",
        "rw [a3_eq_closed]",
        "The input profiles are hypotheses; this is not a derivation of the background from the action.",
    ]
    for snippet in snippets:
        check("original Lean snippet preserved: " + snippet[:44],
              snippet in source and snippet in embedded)

    # ---------- browser checks ----------
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(
            executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
            headless=True, args=["--no-sandbox"],
        )
        page = browser.new_page(viewport={"width": 1440, "height": 1000})
        wire(page, "desktop")
        page.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        page.wait_for_timeout(1500)
        check("three steps render", page.locator(".step").count() == 3, page.locator(".step").count())
        body = page.locator("body").inner_text()
        check("page shows exact kernel name", NAME in body)
        check("page shows kernel kind theorem annotation", 'kind="theorem"' in body)
        check("page badge marks profiles as hypotheses", "PROFILE SIND HYPOTHESEN" in body)
        check("page quotes module comment scope",
              "not a derivation of the background from the action" in body)
        check("page states browser values are approximations",
              "Gleitkomma-Approximationen" in body)
        check("page documents TotDeriv kinship as analogy",
              "TotDeriv.a3_eq_closed" in body and "Analogie" in body)

        def slot():
            return page.locator("#slot-calc").inner_text()

        def expansion():
            return page.locator("#expansion-calc").inner_text()

        def check_lab(a, c, e, g, r, label):
            """Compare both lab panels against the independent reference."""
            ref = ref_compute(a, c, e, g, r)
            s = slot()
            for marker, key in [("q_r = ", "q"), ("F_r = ", "F"), ("p_r = ", "p"),
                                ("a1 = ", "a1"), ("a4 = ", "a4"),
                                ("linke Seite  = ", "left"), ("rechte Seite = ", "right"),
                                ("Residuum = ", "resid")]:
                check(f"{label}: slot {key} matches reference",
                      close(num_after(s, marker), ref[key]),
                      {"browser": num_after(s, marker), "ref": str(ref[key])})
            check(f"{label}: residuum is zero", close(num_after(s, "Residuum = "), 0),
                  num_after(s, "Residuum = "))
            x = expansion()
            check(f"{label}: normal form difference is zero",
                  close(num_after(x, "Differenz der Normalformen = "), 0),
                  num_after(x, "Differenz der Normalformen = "))
            check(f"{label}: normal forms match reference",
                  close(num_after(x, "Normalform links  = "), ref["normL"])
                  and close(num_after(x, "Normalform rechts = "), ref["normR"]),
                  {"browserL": num_after(x, "Normalform links  = "), "refL": str(ref["normL"])})
            if ref["denom1"] != 0 and ref["denom2"] != 0:
                coef1 = num_after(x, "P·R²·Q: links ")
                coef2 = num_after(x, "R·F·Q:  links ")
                check(f"{label}: coefficient P·R²·Q is 1/4 both sides",
                      close(coef1, Fr(1, 4)) and close(num_after(x, "vs rechts ", ), Fr(1, 4)),
                      coef1)
                check(f"{label}: coefficient R·F·Q is -1/2 both sides",
                      close(coef2, Fr(-1, 2)), coef2)

        # default preset (already applied on load)
        check_lab(2, 1, 0, 3, 1, "default")
        check("step counter shows Schritt 1/3", "Schritt 1/3" in page.locator("#step-count").inner_text(),
              page.locator("#step-count").inner_text())

        # preset buttons
        page.click("#preset-second")
        page.wait_for_timeout(300)
        check_lab(1, 3, 2, 1, 2, "preset-second")
        page.click("#preset-q0")
        page.wait_for_timeout(300)
        check_lab(0, 0, 0, 0, 0, "preset-q0")
        s = slot()
        check("preset-q0: q is zero", close(num_after(s, "q_r = "), 0), num_after(s, "q_r = "))
        page.click("#preset-negr")
        page.wait_for_timeout(300)
        check_lab(2, 1, 0, 3, -3, "preset-negr")
        page.click("#preset-default")
        page.wait_for_timeout(300)
        check_lab(2, 1, 0, 3, 1, "preset-default-again")

        # manual slider changes update the labs
        set_range(page, "#pr", 2)
        page.wait_for_timeout(300)
        check_lab(2, 1, 0, 3, 2, "manual-r2")
        set_range(page, "#pr", 1)
        page.wait_for_timeout(300)

        # player: forward/backward through the 3 steps
        page.click("#next")
        page.wait_for_timeout(400)
        check("player advances to step 2", "Schritt 2/3" in page.locator("#step-count").inner_text(),
              page.locator("#step-count").inner_text())
        page.click("#next")
        page.wait_for_timeout(400)
        check("player reaches step 3", "Schritt 3/3" in page.locator("#step-count").inner_text(),
              page.locator("#step-count").inner_text())
        # step 3 preset applies the second parameter set (manual flag was set by
        # the preset clicks above, so the player must NOT overwrite; reset first)
        page.click("#reset")
        page.wait_for_timeout(400)
        check("reset returns to step 1", "Schritt 1/3" in page.locator("#step-count").inner_text(),
              page.locator("#step-count").inner_text())
        page.click("#next")
        page.wait_for_timeout(300)
        page.click("#next")
        page.wait_for_timeout(400)
        s = slot()
        check("step 3 applies second preset (r=2)",
              close(num_after(s, "r = "), 2), num_after(s, "r = "))
        check_lab(1, 3, 2, 1, 2, "player-step3-preset")
        page.click("#prev")
        page.wait_for_timeout(400)
        check("player moves backwards to step 2", "Schritt 2/3" in page.locator("#step-count").inner_text(),
              page.locator("#step-count").inner_text())

        # manual parameter protection: player must not overwrite manual input
        set_range(page, "#pg", 5)
        page.wait_for_timeout(300)
        page.click("#next")
        page.wait_for_timeout(400)
        s = slot()
        check("manual g=5 is not overwritten by player preset",
              close(num_after(s, "g = "), 5), num_after(s, "g = "))
        check("manual note shown", "Manuelle Parameter" in page.locator("#sync-note").inner_text(),
              page.locator("#sync-note").inner_text())
        page.click("#reset")
        page.wait_for_timeout(400)

        # step slider jumps directly
        page.locator("#step-slider").evaluate(
            "(el)=>{el.value='2';el.dispatchEvent(new Event('input',{bubbles:true}));}")
        page.wait_for_timeout(400)
        check("step slider jumps to step 3", "Schritt 3/3" in page.locator("#step-count").inner_text(),
              page.locator("#step-count").inner_text())

        # keyboard control
        page.locator("#proof-player").click()
        page.keyboard.press("ArrowLeft")
        page.wait_for_timeout(400)
        check("keyboard ArrowLeft goes back", "Schritt 2/3" in page.locator("#step-count").inner_text(),
              page.locator("#step-count").inner_text())

        page.screenshot(path=str(out / "e067b2a3radial-a3-eq-closed-desktop.png"), full_page=False)

        # mobile
        mobile = browser.new_page(viewport={"width": 390, "height": 844})
        wire(mobile, "mobile")
        mobile.goto(base + "/" + PAGE_REL, wait_until="domcontentloaded", timeout=60000)
        mobile.wait_for_timeout(1500)
        dims = mobile.evaluate("()=>({scroll:document.documentElement.scrollWidth,inner:window.innerWidth})")
        check("mobile has no horizontal overflow", dims["scroll"] <= dims["inner"] + 1, dims)
        check_lab_mobile = mobile.locator("#slot-calc").inner_text()
        check("mobile lab renders default values",
              close(num_after(check_lab_mobile, "linke Seite  = "), Fr(3, 2)),
              num_after(check_lab_mobile, "linke Seite  = "))
        mobile.screenshot(path=str(out / "e067b2a3radial-a3-eq-closed-mobile.png"), full_page=False)

        browser.close()

    _write_report()
    print(json.dumps({"ok": report["ok"], "checks": len(report["checks"]),
                      "consoleErrors": len(report["consoleErrors"]),
                      "pageErrors": len(report["pageErrors"]),
                      "responseErrors": len(report["responseErrors"]),
                      "report": str(out / "report.json")}, indent=2))
    if not report["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
