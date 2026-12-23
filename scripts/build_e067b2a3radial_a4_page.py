#!/usr/bin/env python3
"""Build the individual bilingual E067B2A3Radial.a4 construction page.

Fail-closed against the frozen source, pin, two official target runs, two
control runs, evidence summary and history. Exact rational fixtures test the
construction; browser numbers remain approximations, not general proofs.
"""
from __future__ import annotations

import hashlib
import html
import json
import math
import os
from fractions import Fraction
from pathlib import Path

from portal_shell import migrate_html

ROOT = Path(__file__).resolve().parent.parent
REPO = Path(os.environ.get("BEWEISE_REPO", str(ROOT.parent / "beweise-repo")))
SOURCE_REL = "eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean"
SOURCE_SHA = "5be7d44901c9600fb618d82db33d3a0d10c0b88c0556219e9fd56775b1a1e5f7"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
ID = "a4-d8afd8733f"
NAME = "E067B2A3Radial.a4"
PIN_REL = "data/proof-atlas/kernel-exports/e067b2a3radial_a4.jsonl"
PIN_SHA = "c0dc3feaff9615a0892c2c41d0dd50c2b5a4574143061a84ba3d21c48d9fdb8c"
EV_REL = "data/proof-atlas/evidence/a4_radial_d8afd8733f_0bf3722"
EVIDENCE_SHA = "93f2078caaf8f67d92bd8d62206841d52be5f5159ff587952640718eb6daa0bd"
HISTORY_SHA = "51a4c6d059f068caafac802e682a1b157ab12e142f16317b1cacff751039dba1"
RUN_SHA = "bd10c01ddaec1d6092a9111543e29d2d7ad3c7554fea30c09c8134718cb80f4c"
CONTROL_SHA = "b7c95cceca6a1f51c48aead04a06cfa442c10e9611de4954488470e22f923704"
TARGET_LINE_SHA = "ef2d954dcca6f1273cf1b107240fab5ec31f394b85d51675f2703fdaa8ed5292"
OLEAN_SHA = "0341da55877016a5044ac012d3b27eb9ef5dc992347efa0e8d7c1bf1ccbe9372"
OUT = ROOT / "proofs/e067b2a3radial-a4.html"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def calculate(a: Fraction, b: Fraction, c: Fraction, d: Fraction,
              e: Fraction, g: Fraction, r: Fraction) -> dict:
    f = a * r + b
    h = c * r + d
    phi = e * r + g
    radicand = f * h
    F = 2 - phi
    # Exact fixture route: only nonnegative perfect squares use this Fraction
    # reference. Other fixtures are checked separately with math.sqrt.
    if radicand < 0:
        # Exact Lean-totalized fixture: Real.sqrt returns zero for x <= 0.
        q = Fraction(0)
        perfect = True
    else:
        root = math.isqrt(radicand.numerator)
        denominator_root = math.isqrt(radicand.denominator)
        perfect = root * root == radicand.numerator and denominator_root * denominator_root == radicand.denominator
        q = Fraction(root, denominator_root) if perfect else None
    return {"f": f, "h": h, "phi": phi, "radicand": radicand, "F": F,
            "q": q, "perfect": perfect,
            "a4": F * q / 2 if q is not None else None,
            "altered": F * q if q is not None else None}


def exact(value: Fraction | None) -> str:
    if value is None:
        return "irrational / siehe Browser-Näherung"
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def main() -> int:
    source_path = REPO / SOURCE_REL
    source_bytes = source_path.read_bytes()
    source = source_bytes.decode("utf-8")
    assert sha(source_path) == SOURCE_SHA and len(source_bytes) == 2765
    source_lines = source_bytes.splitlines(keepends=True)
    target_bytes = source_lines[13]
    target_source = target_bytes.decode("utf-8")
    assert target_source == "noncomputable def a4 (f h φ : ℝ → ℝ) (r : ℝ) : ℝ := F φ r * q f h r / 2\n"
    assert hashlib.sha256(target_bytes).hexdigest() == TARGET_LINE_SHA

    pin_path = ROOT / PIN_REL
    assert sha(pin_path) == PIN_SHA
    pin_lines = pin_path.read_text(encoding="utf-8").splitlines()
    assert pin_lines[0] == "KERNEL_EXPORT_BEGIN" and pin_lines[-1] == "KERNEL_EXPORT_END 1"
    records = [json.loads(line) for line in pin_lines if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == NAME and rec["module"] == "E067B2A3Radial"
    assert rec["kind"] == "def" and not rec["isPrivate"] and not rec["isInternal"]
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert len(rec["typeDeps"]) == 1 and len(rec["proofDeps"]) == 14
    assert rec["elaboratedType"] == "(Real → Real) → (Real → Real) → (Real → Real) → Real → Real"
    for dep in ("E067B2A3Radial.F", "E067B2A3Radial.q", "HDiv.hDiv", "HMul.hMul", "E067B2A3Radial.F._proof_1"):
        assert dep in rec["proofDeps"]
    for dep in (NAME, "TotDeriv.a4", "RiemannHypothesis", "sorryAx"):
        assert dep not in rec["proofDeps"] and dep not in rec["axioms"]

    ev = ROOT / EV_REL
    assert sha(ev / "source-record.json") == EVIDENCE_SHA
    assert sha(ev / "history-verification.json") == HISTORY_SHA
    evidence = json.loads((ev / "source-record.json").read_text(encoding="utf-8"))
    history = json.loads((ev / "history-verification.json").read_text(encoding="utf-8"))
    inputs = json.loads((ev / "reproduction-inputs.json").read_text(encoding="utf-8"))
    assert inputs["officialStatus"] == "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2"
    assert rec["elaboratedType"] == inputs["acceptance"]["elaboratedTypeExact"]
    assert evidence["recordsDeepEqual"] is True and evidence["targetLineSha256"] == TARGET_LINE_SHA
    assert evidence["evidenceStatus"] == "FRESH_TWO_OFFICIAL_LEAN_COMPILES_KERNEL_EXPORT_AND_AXIOM_PROBES_PLUS_TWO_CONTROL_RUNS"
    assert evidence["targetOleanSha256BothRuns"] == OLEAN_SHA and len(evidence["failedAttempts"]) == 2
    assert evidence["negativeControls"]["counterexamplesToDefinitionClaimed"] is False
    assert evidence["consumerScan"]["moduleImportOrOpenFound"] is True
    assert evidence["consumerScan"]["directExternalA4ReferenceFound"] is False
    assert evidence["warningScope"]["expectedAuxiliaryDeclarationWarning"] is True
    assert len(evidence["preexistingEvidence"]) == 3
    for suffix in ("run1", "run2"):
        run = "official-" + suffix
        report_path = ev / run / "reproduction.json"
        assert sha(report_path) == RUN_SHA
        report = json.loads(report_path.read_text(encoding="utf-8"))
        assert report["ok"] and report["recordEqualsPin"] and report["noSorryAx"]
        assert report["targetRecord"] == rec and report["recordCount"] == 11
        assert report["axiomProbe"]["coveredCount"] == report["axiomProbe"]["declarationCount"] == 11
        assert report["exitCodes"] == {"compile": 0, "kernelExport": 0, "axiomProbe": 0}
        control_path = ev / f"official-control-{suffix}" / "reproduction.json"
        assert sha(control_path) == CONTROL_SHA
        control = json.loads(control_path.read_text(encoding="utf-8"))
        assert control["ok"] and control["contamination"]["whitelistRejected"]
        assert control["sorryControl"]["strictCompileRejected"] and control["brokenTarget"]["strictCompileRejected"]
        assert len(control["constructionChecks"]) == 5 and len(control["alteredStatementChecks"]) == 1
    for name in ("AxiomProbe.lean", "compile.log", "kernel-export.raw.log", "axiom-probe.log", "target.jsonl", "reproduction.json"):
        assert (ev / "official-run1" / name).read_bytes() == (ev / "official-run2" / name).read_bytes()
    control_files = sorted(path.name for path in (ev / "official-control-run1").iterdir() if path.is_file())
    for name in control_files:
        assert (ev / "official-control-run1" / name).read_bytes() == (ev / "official-control-run2" / name).read_bytes()
    assert history["targetLineSha256"] == TARGET_LINE_SHA and len(history["results"]) == 2
    for result in history["results"]:
        snapshot = ROOT / result["snapshot"]["path"]
        data = snapshot.read_bytes()
        assert sha(snapshot) == result["snapshot"]["sha256"] == SOURCE_SHA
        assert data.splitlines(keepends=True)[13] == target_bytes

    F = Fraction
    fixtures = {
        "Default: f=4, h=9, φ=1": (F(0), F(4), F(0), F(9), F(0), F(1), F(0)),
        "Einheit: f=h=φ=1": (F(0), F(1), F(0), F(1), F(0), F(1), F(0)),
        "Negatives F: φ=3": (F(0), F(1), F(0), F(1), F(0), F(3), F(0)),
        "Nullprodukt: f=0, h=5": (F(0), F(0), F(0), F(5), F(0), F(0), F(0)),
        "Negativer Radikand: f=-1, h=1": (F(0), F(-1), F(0), F(1), F(0), F(0), F(0)),
        "Linearer zweiter Satz": (F(1), F(1), F(2), F(3), F(1), F(1), F(2)),
    }
    calculated = {name: calculate(*args) for name, args in fixtures.items()}
    default = calculated["Default: f=4, h=9, φ=1"]
    assert default["q"] == 6 and default["F"] == 1 and default["a4"] == 3 and default["altered"] == 6
    unit = calculated["Einheit: f=h=φ=1"]
    assert unit["a4"] == F(1, 2) and unit["altered"] == 1 and unit["a4"] - unit["altered"] == F(-1, 2)
    negative_f = calculated["Negatives F: φ=3"]
    assert negative_f["F"] == -1 and negative_f["a4"] == F(-1, 2)
    zero = calculated["Nullprodukt: f=0, h=5"]
    assert zero["radicand"] == 0 and zero["q"] == 0 and zero["a4"] == 0 and zero["F"] == 2
    negative = calculated["Negativer Radikand: f=-1, h=1"]
    assert negative["radicand"] == -1 and negative["q"] == 0 and negative["a4"] == 0  # Lean totalization fixture
    second = calculated["Linearer zweiter Satz"]
    assert second["f"] == 3 and second["h"] == 7 and second["radicand"] == 21 and second["F"] == -1 and not second["perfect"]
    assert math.isclose(float(second["F"]) * math.sqrt(21) / 2, -math.sqrt(21) / 2, rel_tol=0, abs_tol=1e-15)

    rows = []
    for name, args in fixtures.items():
        got = calculated[name]
        q_text = exact(got["q"])
        a4_text = exact(got["a4"])
        if name == "Linearer zweiter Satz":
            q_text = "√21 ≈ 4.582575695"
            a4_text = "−√21/2 ≈ −2.291287847"
        if name == "Negativer Radikand: f=-1, h=1":
            q_text = "0 (Lean-totalisiert)"
            a4_text = "0 (Lean-totalisiert)"
        rows.append("<tr><td>" + html.escape(name) + "</td><td>" + "</td><td>".join(exact(x) for x in args) +
                    "</td><td>" + exact(got["F"]) + "</td><td>" + exact(got["radicand"]) +
                    "</td><td>" + q_text + "</td><td>" + a4_text + "</td></tr>")
    examples_html = "".join(rows)
    type_deps = "".join(f"<li><code>{html.escape(dep)}</code></li>" for dep in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(dep)}</code></li>" for dep in rec["proofDeps"])
    replacements = {
        "@@ID@@": ID, "@@NAME@@": NAME, "@@SOURCE_SHA@@": SOURCE_SHA, "@@SOURCE_REL@@": SOURCE_REL,
        "@@PIN_REL@@": PIN_REL,
        "@@COMMIT@@": COMMIT, "@@EV@@": EV_REL, "@@PIN_SHA@@": PIN_SHA,
        "@@TARGET_LINE_SHA@@": TARGET_LINE_SHA, "@@ELABORATED@@": html.escape(rec["elaboratedType"]),
        "@@TYPE_DEPS@@": type_deps, "@@PROOF_DEPS@@": proof_deps,
        "@@SOURCE_BYTES@@": str(len(source_bytes)), "@@SOURCE_HTML@@": html.escape(source),
        "@@TARGET_HTML@@": html.escape(target_source), "@@LEAN_VERSION@@": html.escape(evidence["leanVersion"]),
        "@@MATHLIB@@": evidence["mathlibRevision"], "@@EXAMPLES@@": examples_html,
        "@@EVIDENCE_SHA@@": EVIDENCE_SHA, "@@HISTORY_SHA@@": HISTORY_SHA,
        "@@RUN_SHA@@": RUN_SHA, "@@CONTROL_SHA@@": CONTROL_SHA, "@@OLEAN_SHA@@": OLEAN_SHA,
        "@@FIXED_INPUTS_SHA@@": sha(ev / "reproduction-inputs.json"),
        "@@CONTROL_INPUTS_SHA@@": sha(ev / "negative-controls/reproduction-inputs.json"),
    }
    page = r"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico"><title>E067B2A3Radial.a4 – Konstruktion F·q/2</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<header id="theorem-detail"><span class="badge">INDIVIDUELLE DEFINITION · KONSTRUKTIONSEXPLORER · KEIN THEOREM ODER BEWEIS</span>
<h1><code>@@NAME@@</code></h1>
<p class="muted">Individuelle deutsche und englische Definitionsseite · beweise@<code>0bf3722</code> · <code>@@SOURCE_REL@@:14</code><br>
Quell-SHA-256: <code>@@SOURCE_SHA@@</code> · Deklarations-ID: <code>@@ID@@</code><br>
Permanente Ziel-URL: <code>https://error-wtf.github.io/ssz-research-portal/proofs/e067b2a3radial-a4.html</code></p>
<p><a href="https://github.com/error-wtf/beweise/blob/@@COMMIT@@/@@SOURCE_REL@@#L14">Original-Lean-Quelle</a> · <a href="../@@PIN_REL@@">Kernel-Pin</a> · <a href="../@@EV@@/source-record.json">Formale Evidenz</a> · <a href="../@@EV@@/official-control-run1/reproduction.json">Konstruktions- und Negativkontrollen</a> · <a href="../@@EV@@/history-verification.json">Historienvergleich</a></p></header>

<section><h2>1. Frage, Bedeutung und exakte Definition</h2><div class="panel">
<p><strong>Welche Frage beantwortet diese Deklaration?</strong> Sie ist kein Satz und beantwortet keine Wahrheitsfrage. Sie legt genau fest, wie aus den drei Funktionsprofilen \(f,h,\varphi:\mathbb R\to\mathbb R\) und einem radialen Punkt \(r\) der reelle Slot \(a4(f,h,\varphi)(r)\) konstruiert wird.</p>
<p><strong>Warum ist das relevant?</strong> Innerhalb desselben Moduls wird \(a4\) in \(a3(f,h,p,\varphi)(r)=-p(r)a1(f,h)(r)/2-r\,a4(f,h,\varphi)(r)\) verwendet; auch <code>a3_eq_closed</code> faltet diese Definition auf. Die Seite untersucht diese eine Konstruktion und ihre tatsächlichen Abhängigkeiten individuell, statt einen generischen Quelltext-Stepper als mathematische Kuration auszugeben.</p>
<p class="formula">\[F(\varphi)(r)=2-\varphi(r),\qquad q(f,h)(r)=\sqrt{f(r)\,h(r)},\]</p>
<p class="formula">\[\boxed{a4(f,h,\varphi)(r)=\frac{F(\varphi)(r)\,q(f,h)(r)}{2}}.\]</p>
<p><strong>Mathematische Schwierigkeit:</strong> Es handelt sich um eine Definition höherer Stufe mit drei Funktionsargumenten. Zudem ist Leans <code>Real.sqrt</code> total: Für \(x\le0\) gilt in dieser Formalisierung \(\sqrt x=0\). Das ist eine Konvention der Totalisierung, keine physikalische Definitionsbereichs- oder Regularitätsaussage.</p>
<h3>Originaldefinition (Zeile 14)</h3><pre>@@TARGET_HTML@@</pre>
<h3>Elaborierter Kernel-Typ (trustLevel 0, Normalform)</h3><pre>@@ELABORATED@@</pre>
<p>Der Typ beschreibt drei Argumente <code>Real → Real</code>, danach <code>Real</code> und Ergebnis <code>Real</code>. <strong>Funktion im Modul:</strong> <code>a3</code> in Zeile 16 und <code>a3_eq_closed</code> in Zeile 21 sind echte interne Consumer. <code>CheckRadial.lean</code> importiert/öffnet das Modul, referenziert <code>a4</code> aber nicht direkt. Andere unqualifizierte <code>a4</code>-Namen in anderen Namespaces sind keine Consumer dieser Deklaration.</p>
</div></section>

<section><h2>2. Voraussetzungen und verwendete Definitionen</h2><div class="panel"><ul class="checklist">
<li><strong>Keine Theorem-Voraussetzungen:</strong> Als <code>noncomputable def</code> hat <code>a4</code> keine Hypothesen und keine zu beweisende Konklusion. Alle reellen Funktionswerte und \(r\) sind als Argumente zugelassen.</li>
<li><a href="../proof-atlas.html#id=f-2dc18c2b6b"><code>E067B2A3Radial.F</code></a> (Zeile 11): \(F(\varphi)(r)=2-\varphi(r)\).</li>
<li><a href="../proof-atlas.html#id=q-5878e7417b"><code>E067B2A3Radial.q</code></a> (Zeile 12): \(q(f,h)(r)=\operatorname{Real.sqrt}(f(r)h(r))\).</li>
<li>Division durch die von null verschiedene reelle Konstante \(2\); die Literal-Abhängigkeit führt über <code>OfNat.ofNat</code>, <code>Real.instNatCast</code> und das auto-erzeugte <code>F._proof_1</code>.</li>
<li>Der Modulkommentar bleibt verbindlich: <em>„The input profiles are hypotheses; this is not a derivation of the background from the action.“</em> Die Profile werden nicht aus einer Wirkung hergeleitet.</li>
</ul></div></section>

<section><h2>3. Vollständige menschenlesbare Konstruktionsbeschreibung</h2><div class="panel">
<ol><li><strong>Profile auswerten.</strong> Für gegebene \(f,h,\varphi\) und \(r\) bilde \(f(r)\), \(h(r)\) und \(\varphi(r)\). Dies sind Funktionsanwendungen, keine zusätzlichen Annahmen.</li>
<li><strong>\(F\) konstruieren.</strong> Setze \(F=2-\varphi(r)\) gemäß Zeile 11. Das Vorzeichen von \(F\) ist frei und kann positiv, null oder negativ sein.</li>
<li><strong>\(q\) konstruieren.</strong> Bilde \(x=f(r)h(r)\) und \(q=\operatorname{Real.sqrt}x\) gemäß Zeile 12. Für \(x>0\) ist dies die übliche nichtnegative Wurzel; für \(x\le0\) liefert Leans Totalisierung \(0\).</li>
<li><strong>Produkt und Halbierung.</strong> Setze \(a4=Fq/2\) gemäß Zeile 14. Die Kontrollseite unterscheidet diesen Wert ausdrücklich von der veränderten Formel \(Fq\) ohne <code>/2</code>.</li>
<li><strong>Einordnung.</strong> Die Konstruktion ist damit vollständig erklärt. Eine Ableitung von \(a4\), eine Clock-Auswahl oder eine physikalische Interpretation wäre ein separater Satz beziehungsweise eine zusätzliche Modellannahme und wird hier nicht behauptet.</li>
</ol><p>Dies ist eine typgerechte Konstruktionskette für eine Definition, keine erfundene Theorem-Herleitung und kein InfoTree-Export.</p>
</div></section>

<section id="visualization"><h2>4. Individueller interaktiver Konstruktions-Explorer</h2><div class="panel" id="a4-lab" data-active-step="0">
<p>Die Profile im Labor sind \(f(r)=ar+b\), \(h(r)=cr+d\) und \(\varphi(r)=er+g\). Verändere alle sieben reellen Parameter unabhängig. Der Explorer berechnet \(f(r),h(r),\varphi(r)\), den Radikanden, \(F\), \(q\), \(a4\) und die veränderte Größe \(Fq\) ohne <code>/2</code>. Der Graph berechnet \(q\) und \(a4\) an 81 Stellen \(r\in[-5,5]\) neu; negative Radikandenintervalle werden gemäß Lean totalisiert und gezählt.</p>
<div class="controls"><label>a <input id="a4-a" type="text" inputmode="decimal" value="0"></label><label>b <input id="a4-b" type="text" inputmode="decimal" value="4"></label><label>c <input id="a4-c" type="text" inputmode="decimal" value="0"></label><label>d <input id="a4-d" type="text" inputmode="decimal" value="9"></label></div>
<div class="controls"><label>e <input id="a4-e" type="text" inputmode="decimal" value="0"></label><label>g <input id="a4-g" type="text" inputmode="decimal" value="1"></label><label>r <input id="a4-r" type="text" inputmode="decimal" value="0"></label></div>
<div class="controls"><button data-a4-preset="default" type="button">Default: a4=3</button><button data-a4-preset="unit" type="button">Einheit: a4=1/2</button><button data-a4-preset="negativeF" type="button">F&lt;0</button><button data-a4-preset="zero" type="button">Nullprodukt</button><button data-a4-preset="negativeRadicand" type="button">Negativer Radikand</button><button data-a4-preset="second" type="button">Zweiter Satz: √21</button><button data-a4-preset="invalid" type="button">Ungültige Eingabe</button></div>
<p><span id="a4-status" class="badge">Status</span> <span id="a4-domain" class="badge">Real.sqrt-Konvention</span></p>
<pre id="a4-calc" class="viz-output" aria-live="polite"></pre>
<svg id="a4-plot" viewBox="0 0 640 260" role="img" aria-label="Funktionsgraphen von q und a4 über dem Radialpunkt">
<rect class="plot-background" x="0" y="0" width="640" height="260"/>
<line x1="40" y1="130" x2="600" y2="130" stroke="currentColor"/><line x1="40" y1="20" x2="40" y2="230" stroke="currentColor"/>
<path id="a4-q-path" fill="none" stroke="#4c78a8" stroke-width="3"/><path id="a4-value-path" fill="none" stroke="#f58518" stroke-width="3"/>
<line id="a4-r-marker" x1="320" y1="20" x2="320" y2="230" stroke="#54a24b" stroke-width="2"/>
<circle id="a4-q-point" cx="320" cy="130" r="5" fill="#4c78a8"/><circle id="a4-value-point" cx="320" cy="130" r="5" fill="#f58518"/>
<text x="45" y="35" fill="#4c78a8">q(r)</text><text x="90" y="35" fill="#f58518">a4(r)</text><text x="45" y="250" fill="currentColor">r ∈ [−5,5], grüne Marke: aktuelles r</text>
</svg><p id="a4-plot-note" class="muted" aria-live="polite"></p>
<p class="muted">Browserrechnung mit IEEE-Doubles und Rundung; die exakten rationalen Fixtures stehen separat unten. Numerische Samples sind keine allgemeinen Beweise. Bei nicht endlichen oder nicht parsebaren Eingaben werden Werte und Graph als ungültig gekennzeichnet.</p>
</div></section>

<section id="proof-player"><h2>5. Individueller Konstruktionsexplorer-Player</h2><div class="panel" tabindex="0" aria-label="Konstruktionsexplorer, Tastatur: Pfeile, Leertaste, R">
<p class="small muted">Die Queue-Bezeichnung <code>proofPlayer</code> ist hier technisch historisch; inhaltlich handelt es sich ausschließlich um einen <strong>Konstruktionsexplorer für eine Definition</strong>. Fünf autorierte Schritte synchronisieren Formel, Erklärung, Original-Lean und Labor/Graph. Es werden keine Tactic- oder InfoTree-Zwischenziele erfunden.</p>
<div class="controls"><button id="a4-prev" type="button">← Vorheriger</button><button id="a4-next" type="button">Nächster →</button><button data-a4-step="0" type="button">1 Profile</button><button data-a4-step="1" type="button">2 F</button><button data-a4-step="2" type="button">3 q</button><button data-a4-step="3" type="button">4 /2</button><button data-a4-step="4" type="button">5 Scope</button><button id="a4-play" type="button">Automatisch ▶</button><button id="a4-pause" type="button">Pause</button><button id="a4-restart" type="button">Neustart</button><button id="a4-fullscreen" type="button">Vollbild</button></div>
<label>Tempo (ms) <input id="a4-speed" type="number" min="200" max="10000" step="100" value="1400"></label>
<label>Zeitleiste <input id="a4-timeline" type="range" min="0" max="4" step="1" value="0"></label><span id="a4-step-count">Schritt 1/5</span>
<div class="grid"><div class="panel"><h3 id="a4-step-formula">Profile und Punkt</h3><p id="a4-step-note"></p><pre id="a4-step-lean"></pre></div><div class="panel"><h3>Synchronisation</h3><p>Schritt 2 hebt \(F\), Schritt 3 \(q\) und den Radikandenstatus, Schritt 4 \(a4\) und die Differenz zur Formel ohne <code>/2</code> hervor. Der Graph und die aktuellen Zahlen bleiben dieselben mathematischen Objekte.</p><p id="a4-sync-note" class="muted"></p></div></div>
<div class="a4-step" data-formula="f(r), h(r), φ(r) und r" data-note="Die drei Profile und der Radialpunkt werden unabhängig ausgewertet." data-lean="noncomputable def a4 (f h φ : ℝ → ℝ) (r : ℝ) : ℝ := ..."></div>
<div class="a4-step" data-formula="F = 2 − φ(r)" data-note="Zeile 11 konstruiert F; sein Vorzeichen bleibt frei." data-lean="noncomputable def F (φ : ℝ → ℝ) (r : ℝ) : ℝ := 2 - φ r"></div>
<div class="a4-step" data-formula="q = Real.sqrt (f(r)·h(r))" data-note="Zeile 12: positive Radikanden verwenden die Wurzel; x≤0 wird in Lean zu 0 totalisiert." data-lean="noncomputable def q (f h : ℝ → ℝ) (r : ℝ) : ℝ := Real.sqrt (f r * h r)"></div>
<div class="a4-step" data-formula="a4 = F·q/2; verändert: F·q" data-note="Zeile 14 multipliziert und halbiert. Die Differenz zur veränderten Formel ohne /2 wird sichtbar." data-lean="noncomputable def a4 (f h φ : ℝ → ℝ) (r : ℝ) : ℝ := F φ r * q f h r / 2"></div>
<div class="a4-step" data-formula="a3 verwendet a4; keine Physik folgt" data-note="Interne Consumer und wissenschaftliche Grenzen; keine Ableitung oder Clock-Auswahl wird behauptet." data-lean="noncomputable def a3 ... := -p r * a1 f h r / 2 - r * a4 f h φ r"></div>
</div></section>

<section><h2>6. Beispiele und Grenzfälle</h2><div class="panel"><p>Die rationalen Werte wurden vor dem Rendern mit <code>fractions.Fraction</code> berechnet und assertiert. Die Spalten a,b,c,d,e,g,r beziehen sich auf die linearen Laborprofile. „Lean-totalisiert“ bezeichnet ausschließlich die formale <code>Real.sqrt</code>-Konvention.</p>
<div class="table-wrap"><table><thead><tr><th>Fall</th><th>a</th><th>b</th><th>c</th><th>d</th><th>e</th><th>g</th><th>r</th><th>F</th><th>f·h</th><th>q</th><th>a4</th></tr></thead><tbody>@@EXAMPLES@@</tbody></table></div>
<ul><li><strong>Vorzeichen von \(F\):</strong> \(\varphi(r)=1\) ergibt \(F=1\), \(\varphi(r)=3\) ergibt \(F=-1\); bei \(f=h=1\) wechseln die Werte \(a4=1/2\) und \(a4=-1/2\).</li>
<li><strong>Nullprodukt:</strong> \(f(r)h(r)=0\) ergibt \(q=0\) und damit \(a4=0\), unabhängig vom endlichen \(F\).</li>
<li><strong>Negativer Radikand:</strong> \(f(r)h(r)=-1\) ergibt nach Lean \(q=0\) und \(a4=0\). Das ist kein Gegenbeispiel zur Definition und kein Nachweis eines physikalischen Definitionsbereichs.</li>
<li><strong>Irrationaler Wert:</strong> Der zweite Satz hat \(f(r)h(r)=21\), \(F=-1\), also \(q=\sqrt{21}\) und \(a4=-\sqrt{21}/2\); die Browseranzeige ist eine Näherung.</li>
<li><strong>Veränderte Formel:</strong> Beim Einheitsfixture ist \(a4=1/2\), aber \(Fq=1\). Das verworfene Weglassen von <code>/2</code> verändert also tatsächlich den mathematischen Gegenstand.</li></ul>
</div></section>

<section><h2>7. Konstruktionschecks und Negativkontrollen</h2><div class="panel"><ul>
<li>Fünf Lean-Checks importieren das unveränderte Zielmodul und sein frisch erzeugtes <code>olean</code>: Einheit \(1/2\), negatives \(F\) \(-1/2\), Nullprodukt, negativer Radikand mit Totalisierung und die Unterscheidung von \(Fq\) ohne <code>/2</code>. Sie heißen <strong>constructionChecks</strong>, nicht Gegenbeispiele zur Definition.</li>
<li>Nur der letzte Check ist zugleich ein <strong>alteredStatementCheck</strong> gegen die veränderte Formel ohne Division; kein Gegenbeispiel zu <code>a4</code> wird behauptet.</li>
<li>Ein injiziertes Axiom <code>radialA4ArchiveContamination</code> wird von der Probe erkannt und von der Whitelist abgelehnt. <code>sorry</code> und eine selbstreferenzielle Mutation \(F\varphi r\mapsto a4f h\varphi r\) scheitern strikt ohne <code>olean</code>.</li>
<li>Beide offiziellen Kontrollläufe sind byte-identisch. Der erste preliminary Kontrollversuch mit einem nicht mehr passenden Wurzel-Hilfslemma bleibt als fehlgeschlagener Versuch sichtbar; er wird nicht als offizieller Fehlschlag-Nachweis umetikettiert.</li>
</ul></div></section>

<section><h2>8. Formale Verifikation und Provenienz</h2><div class="panel">
<p>Quelldatei: @@SOURCE_BYTES@@ Bytes, SHA-256 <code>@@SOURCE_SHA@@</code>; Zielzeile 14: SHA-256 <code>@@TARGET_LINE_SHA@@</code>; Commit <code>@@COMMIT@@</code>.</p>
<p>Pin <code>@@PIN_REL@@</code>, SHA-256 <code>@@PIN_SHA@@</code>: Kind <code>def</code>, 1 typeDep, 14 proofDeps, genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; kein <code>sorryAx</code>, keine Self-/TotDeriv-/RH-Abhängigkeit.</p>
<p>Fixed Inputs SHA-256 <code>@@FIXED_INPUTS_SHA@@</code> vor den offiziellen Läufen eingefroren. Zwei frische Coordinator-Läufe mit Ganzdatei-Compile, trustLevel-0-Export aller 11 Kernel-Konstanten und target-first Axiomprobe 11/11 jeweils Exit 0; sechs Textartefakte und Ziel-<code>olean</code> byte-identisch. Report jeweils <code>@@RUN_SHA@@</code>, <code>olean</code> <code>@@OLEAN_SHA@@</code>. Zwei Kontrollläufe jeweils <code>@@CONTROL_SHA@@</code>; Kontroll-Inputs <code>@@CONTROL_INPUTS_SHA@@</code>.</p>
<p><strong>Warnscope:</strong> Der Ganzdatei-Compile läuft mit <code>warningAsError=true</code> und ohne Warnung. Die Axiomprobe läuft bewusst ohne <code>warningAsError</code>, um das auto-erzeugte <code>F._proof_1</code> abzudecken; seine <code>auxLemma</code>-Warnung zur Instabilität über Refaktorisierungen ist im Log erhalten und wird nicht als Warnungsfreiheit ausgegeben.</p>
<p>@@LEAN_VERSION@@ · Mathlib <code>@@MATHLIB@@</code>. Evidence <code>@@EVIDENCE_SHA@@</code>, Historie <code>@@HISTORY_SHA@@</code>. Drei ältere Sister-Exporte enthalten deep-gleiche Records, sind aber nur Vergleichsevidenz. <strong>Kein neuer Nanoda-Replay, kein Gesamt-Repository-Build, keine externe Drittprüfung und kein InfoTree-Export.</strong></p>
<details><summary>Vollständigen Original-Lean-Code des Moduls anzeigen</summary><pre id="lean-proof">@@SOURCE_HTML@@</pre></details>
<details><summary>Exakte Zielzeile anzeigen</summary><pre id="a4-target-source">@@TARGET_HTML@@</pre></details>
<details><summary>1 tatsächliche typeDep</summary><ul>@@TYPE_DEPS@@</ul></details>
<details><summary>14 tatsächliche proofDeps</summary><ul>@@PROOF_DEPS@@</ul></details>
</div></section>

<section><h2>9. Wissenschaftliche Gültigkeitsgrenzen</h2><div class="panel"><ul class="checklist">
<li>Erfasst und erklärt ist genau die Definition <code>a4 = F·q/2</code> sowie ihre Verwendung in <code>a3</code> und <code>a3_eq_closed</code>.</li>
<li>Nicht bewiesen werden eine Ableitung von <code>a4</code>, Regularität von <code>q</code>, eine Herleitung der Profile aus einer Wirkung, eine physikalische Clock-Auswahl oder eine empirische Vorhersage.</li>
<li>Die Totalisierung negativer Radikanden ist eine Lean-Konvention und keine physikalische Modellvalidierung.</li>
<li>Kein RH-, M1/T09- oder SSZ-Abschluss; keine Übertragbarkeit auf <code>TotDeriv.a4</code> oder andere Kopien-IDs.</li>
<li>Lokale Coordinator-Evidenz ist nicht mit Nanoda oder externer Drittprüfung gleichzusetzen; öffentliche Erreichbarkeit wird separat nachgewiesen.</li>
</ul></div></section>

<section><h2>10. Historische Entwicklung</h2><div class="panel"><p><code>git log --all</code> findet genau einen die Zieldatei verändernden Commit, <code>16568c2f877590567ca5e873bbb7d75b7edc41b1</code>; <code>git ls-files</code> findet genau eine getrackte Datei dieses Namens. Die Snapshots aus Einführung und HEAD <code>0bf3722</code> sind byte-identisch, einschließlich Zielzeile 14. Es gibt keine zweite Build-Kopie, die hier vorgetäuscht würde. Das ist begrenzte Coordinator-Historievidenz, keine allgemeine Versionsunabhängigkeit über andere Pfade oder Repositories.</p></div></section>

<section><h2>11. Weiterführende mathematische Seiten</h2><div class="panel"><ul>
<li><a href="e067b2a3radial-a1.html"><code>E067B2A3Radial.a1</code></a>: benachbarter Slot desselben Moduls.</li>
<li><a href="e067b2a3radial-a3.html"><code>E067B2A3Radial.a3</code></a>: direkter interner Consumer von <code>a4</code>.</li>
<li><a href="e067b2a3radial-a3-eq-closed.html"><code>E067B2A3Radial.a3_eq_closed</code></a>: faltet <code>a3,a1,a4</code> zur geschlossenen Ringform.</li>
<li><a href="../proof-atlas.html#id=@@ID@@">Proof Atlas: diese Deklaration</a> · <a href="../proofs.html">Proofs-Bibliothek</a></li>
<li><a href="../evidence.html">Evidence</a> · <a href="../theory.html">Theory</a> · <a href="../tests.html">Tests</a> · <a href="../reproducibility.html">Reproducibility</a></li>
</ul></div></section>

<section lang="en" id="english"><h2>12. Complete English mathematical version</h2><div class="panel">
<h3>Question and exact definition</h3><p><code>E067B2A3Radial.a4</code> is a <code>noncomputable def</code>, not a theorem. For profiles \(f,h,\varphi:\mathbb R\to\mathbb R\) and \(r\in\mathbb R\), it constructs \(a4(f,h,\varphi)(r)=F(\varphi)(r)q(f,h)(r)/2\), where \(F(\varphi)(r)=2-\varphi(r)\) and \(q(f,h)(r)=\operatorname{Real.sqrt}(f(r)h(r))\). Its elaborated kernel type is <code>(Real → Real) → (Real → Real) → (Real → Real) → Real → Real</code>. There are no theorem hypotheses or conclusion.</p>
<h3>Complete construction</h3><ol><li>Evaluate \(f(r),h(r),\varphi(r)\).</li><li>Construct \(F=2-\varphi(r)\) by line 11; its sign is unrestricted.</li><li>Construct \(q=\operatorname{Real.sqrt}(f(r)h(r))\) by line 12. Lean's total <code>Real.sqrt</code> returns zero for a nonpositive radicand; this is a formal totalization convention, not a physical domain claim.</li><li>Construct \(a4=Fq/2\) by line 14. Omitting <code>/2</code> gives a different expression; at \(f=h=\varphi=1\), the actual value is \(1/2\), while \(Fq=1\).</li><li>Within the same module, <code>a3</code> uses <code>a4</code> in line 16 and <code>a3_eq_closed</code> unfolds it in line 21. No derivative, clock selection, or physical interpretation follows from the definition alone.</li></ol>
<h3>Interactive construction explorer</h3><p>The laboratory independently varies \(a,b,c,d,e,g,r\) in \(f(r)=ar+b\), \(h(r)=cr+d\), \(\varphi(r)=er+g\). It recomputes all profile values, the radicand, \(F,q,a4\), and the altered value \(Fq\). The SVG recomputes \(q(r)\) and \(a4(r)\) at 81 points on \([-5,5]\), marks the current \(r\), and counts intervals using Lean's negative-radicand totalization. Invalid, nonparseable, nonfinite, or overflowing inputs are marked instead of being presented as mathematical values. Five individual construction steps synchronize formulas, explanations, original Lean lines, numerical values, and graph highlighting; they are not invented tactic goals.</p>
<h3>Examples, edge cases, and controls</h3><p>At \(f=4,h=9,\varphi=1\), \(F=1,q=6,a4=3\). At \(f=h=\varphi=1\), \(a4=1/2\). At \(f=h=1,\varphi=3\), \(F=-1,a4=-1/2\). A zero product gives \(q=a4=0\). A radicand of \(-1\) gives \(q=a4=0\) under Lean's totalization. Another fixture gives \(f(r)h(r)=21,F=-1,a4=-\sqrt{21}/2\), with only a floating-point browser approximation. Two official control runs compile five actual-target construction checks, detect and reject an injected axiom, strictly reject <code>sorry</code>, and strictly reject a self-referential target mutation. These are not counterexamples to a definition.</p>
<h3>Formal evidence and limits</h3><p>The separate trustLevel-0 pin has one type dependency, 14 proof dependencies, and exactly <code>Classical.choice</code>, <code>Quot.sound</code>, and <code>propext</code>. Two fresh official Coordinator whole-file compile/export/target-first axiom-probe runs cover all 11 module constants and are byte-identical, as are two control runs. The strict whole-file compile has no warnings; the axiom probe intentionally runs without <code>warningAsError</code> to cover auto-generated <code>F._proof_1</code>, and its auxLemma instability warning is preserved. Two byte-identical Git snapshots exist; three older sister exports are comparison evidence only. No new Nanoda replay, whole-repository build, external third-party review, InfoTree export, RH/M1/T09/SSZ closure, physical clock selection, empirical validation, or completion of another copy ID is claimed.</p>
</div></section>

<script>
(function(){
'use strict';
var el=function(id){return document.getElementById(id);};
var ids=['a4-a','a4-b','a4-c','a4-d','a4-e','a4-g','a4-r'];
var presets={default:[0,4,0,9,0,1,0],unit:[0,1,0,1,0,1,0],negativeF:[0,1,0,1,0,3,0],zero:[0,0,0,5,0,0,0],negativeRadicand:[0,-1,0,1,0,0,0],second:[1,1,2,3,1,1,2],invalid:['abc',4,0,9,0,1,0]};
var currentStep=0,timer=null;
function fmt(x){if(!Number.isFinite(x))return String(x);if(Object.is(x,-0))return '0';return String(Number(x.toFixed(12)));}
function leanSqrt(x){return x>0?Math.sqrt(x):0;}
function valuesAt(v,r){var f=v[0]*r+v[1],h=v[2]*r+v[3],phi=v[4]*r+v[5],rad=f*h,F=2-phi,q=leanSqrt(rad);return {f:f,h:h,phi:phi,rad:rad,F:F,q:q,a4:F*q/2,altered:F*q};}
function pathFor(v,key){var pts=[],valid=true,min=0,max=0;for(var i=0;i<=80;i++){var r=-5+i/8,z=valuesAt(v,r)[key];if(!Number.isFinite(z)){valid=false;break;}pts.push([r,z]);min=Math.min(min,z);max=Math.max(max,z);}if(!valid)return {d:'',min:0,max:0,valid:false};return {pts:pts,min:min,max:max,valid:true};}
function updatePlot(v,current){var q=pathFor(v,'q'),a=pathFor(v,'a4');var finite=q.valid&&a.valid&&Number.isFinite(current.rad)&&Number.isFinite(current.q)&&Number.isFinite(current.a4);if(!finite){el('a4-q-path').setAttribute('d','');el('a4-value-path').setAttribute('d','');el('a4-plot-note').textContent='Graph ungültig: nicht endliche oder übergelaufene Werte.';return {finite:false,negativeSamples:0};}
 var scale=Math.max(1,Math.abs(q.min),Math.abs(q.max),Math.abs(a.min),Math.abs(a.max));function x(r){return 40+(r+5)*56;}function y(z){return 130-z/scale*100;}
 function makePath(result){return result.pts.map(function(p,i){return (i?'L':'M')+x(p[0]).toFixed(3)+','+y(p[1]).toFixed(3);}).join(' ');}
 el('a4-q-path').setAttribute('d',makePath(q));el('a4-value-path').setAttribute('d',makePath(a));var r=Math.max(-5,Math.min(5,current.rValue));el('a4-r-marker').setAttribute('x1',String(x(r)));el('a4-r-marker').setAttribute('x2',String(x(r)));
 el('a4-q-point').setAttribute('cx',String(x(r)));el('a4-q-point').setAttribute('cy',String(y(current.q)));el('a4-value-point').setAttribute('cx',String(x(r)));el('a4-value-point').setAttribute('cy',String(y(current.a4)));
 var negativeSamples=0;for(var i=0;i<=80;i++){if(valuesAt(v,-5+i/8).rad<0)negativeSamples++;}
 el('a4-plot-note').textContent='81 Punkte neu berechnet; Skala |wert|≤'+fmt(scale)+'; negative Radikanden-Samples: '+negativeSamples+'/81 (dort q=0 nach Lean-Totalisierung).';return {finite:true,negativeSamples:negativeSamples};
}
function renderStep(index){currentStep=Math.max(0,Math.min(4,index));var steps=document.querySelectorAll('.a4-step');steps.forEach(function(step,i){step.classList.toggle('active',i===currentStep);});el('a4-timeline').value=String(currentStep);el('a4-step-count').textContent='Schritt '+(currentStep+1)+'/5';document.querySelectorAll('[data-a4-step]').forEach(function(button){button.setAttribute('aria-pressed',Number(button.getAttribute('data-a4-step'))===currentStep?'true':'false');});var active=steps[currentStep];el('a4-step-formula').textContent=active.getAttribute('data-formula');el('a4-step-note').textContent=active.getAttribute('data-note');el('a4-step-lean').textContent=active.getAttribute('data-lean');el('a4-lab').setAttribute('data-active-step',String(currentStep));el('a4-q-path').setAttribute('opacity',currentStep===2||currentStep===3?'1':'.45');el('a4-value-path').setAttribute('opacity',currentStep===3||currentStep===4?'1':'.45');el('a4-sync-note').textContent=['Aktive Werte: f(r), h(r), φ(r) und r.','Aktive Werte: F und φ(r).','Aktive Werte: Radikand, q und Totalisierungsstatus.','Aktive Werte: a4, Fq ohne /2 und ihre Differenz.','Aktive Werte: Scope und interne a3-Verwendung.'][currentStep];}
function update(){var raw=ids.map(function(id){return el(id).value.trim();});var v=raw.map(function(x){return x===''?NaN:Number(x);});var inputsFinite=v.every(Number.isFinite);var current=valuesAt(v,v[6]);current.rValue=v[6];var computed=[current.f,current.h,current.phi,current.rad,current.F,current.q,current.a4,current.altered];var finite=inputsFinite&&computed.every(Number.isFinite);var lines=['mode = linear-profiles','finite = '+finite,'a = '+fmt(v[0]),'b = '+fmt(v[1]),'c = '+fmt(v[2]),'d = '+fmt(v[3]),'e = '+fmt(v[4]),'g = '+fmt(v[5]),'r = '+fmt(v[6])];if(finite){lines.push('f_r = '+fmt(current.f),'h_r = '+fmt(current.h),'phi_r = '+fmt(current.phi),'radicand = '+fmt(current.rad),'F_r = '+fmt(current.F),'q_r = '+fmt(current.q),'a4 = '+fmt(current.a4),'altered_without_div_two = '+fmt(current.altered),'altered_residual = '+fmt(current.a4-current.altered));el('a4-status').textContent='ENDLICHE KONSTRUKTION';el('a4-domain').textContent=current.rad<0?'NEGATIVER RADIKAND: q=0 NACH LEAN':current.rad===0?'NULLRADIKAND: q=0':'POSITIVER RADIKAND: q≥0';}else{lines.push('f_r = n/a','h_r = n/a','phi_r = n/a','radicand = n/a','F_r = n/a','q_r = n/a','a4 = n/a','altered_without_div_two = n/a','altered_residual = n/a');el('a4-status').textContent='UNGÜLTIG / NICHT ENDLICH / OVERFLOW';el('a4-domain').textContent='KEINE NUMERISCHE KONSTRUKTION';}
 el('a4-calc').textContent=lines.join('\n');var plot=updatePlot(v,current);if(!finite)el('a4-plot-note').textContent='Graph ungültig: Eingabe oder Berechnung nicht endlich.';renderStep(currentStep);return {finite:finite,negativeSamples:plot.negativeSamples};}
function stop(){if(timer){clearInterval(timer);timer=null;}el('a4-play').textContent='Automatisch ▶';}
function go(index){stop();renderStep(index);}
function play(){if(timer){stop();return;}el('a4-play').textContent='Pause ⏸';timer=setInterval(function(){if(currentStep>=4){stop();return;}renderStep(currentStep+1);},Math.max(200,Number(el('a4-speed').value)||1400));}
ids.forEach(function(id){el(id).addEventListener('input',update);});document.querySelectorAll('[data-a4-preset]').forEach(function(button){button.addEventListener('click',function(){var values=presets[button.getAttribute('data-a4-preset')];ids.forEach(function(id,i){el(id).value=String(values[i]);});update();});});
el('a4-prev').onclick=function(){go(currentStep-1);};el('a4-next').onclick=function(){go(currentStep+1);};el('a4-restart').onclick=function(){go(0);};el('a4-play').onclick=play;el('a4-pause').onclick=stop;el('a4-timeline').oninput=function(){go(Number(el('a4-timeline').value));};document.querySelectorAll('[data-a4-step]').forEach(function(button){button.onclick=function(){go(Number(button.getAttribute('data-a4-step')));};});el('a4-fullscreen').onclick=async function(){var root=el('proof-player');if(document.fullscreenElement){await document.exitFullscreen();}else if(root.requestFullscreen){await root.requestFullscreen();}};el('proof-player').addEventListener('keydown',function(event){if(event.key==='ArrowRight'){event.preventDefault();go(currentStep+1);}if(event.key==='ArrowLeft'){event.preventDefault();go(currentStep-1);}if(event.key===' '){event.preventDefault();play();}if(event.key==='r'||event.key==='R'){go(0);}});update();renderStep(0);
})();
</script></body></html>
"""
    for marker, value in replacements.items():
        page = page.replace(marker, value)
    assert "@@" not in page, "unresolved page marker"
    page = migrate_html(page, ROOT, OUT)
    OUT.write_text(page, encoding="utf-8")
    print("PAGE", OUT, len(page.encode("utf-8")), sha(OUT))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
