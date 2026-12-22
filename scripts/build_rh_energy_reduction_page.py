#!/usr/bin/env python3
"""Build the individual energy_reduction research page from frozen evidence.

Two fresh official Lean runs and two negative-control runs are verified fail-closed.
Exact rational fixtures are implementation checks, never a substitute for the proof.
"""
from __future__ import annotations

import hashlib
import html
import json
import os
from fractions import Fraction
from pathlib import Path

from portal_shell import migrate_html

ROOT = Path(__file__).resolve().parent.parent
REPO = Path(os.environ.get("BEWEISE_REPO", str(ROOT.parent / "beweise-repo")))
SOURCE_REL = "eigen/riemann/lean-bridge/EnergyReduction.lean"
SOURCE_SHA = "eda102a09c30872785cfb20bf5484b6c8aee7e8f573d0276a31a4f62057a9333"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
ID = "energy_reduction-1aed8cb6e3"
PIN_REL = "data/proof-atlas/kernel-exports/energy_reduction.jsonl"
PIN_SHA = "3f7dabd4937a2927579fdfde43d44f65673b32dad6c8429be7e684bd708d95f7"
EV_REL = "data/proof-atlas/evidence/energy_reduction_1aed8cb6e3_0bf3722"
EVIDENCE_SHA = "bebc3d0c08f7be1e08952894b176d5840540fb1707f36fad89bf162d78ae661c"
HISTORY_SHA = "384ba5c816f0bc9063f46f1c90f88abd0104dd6b5a9f65ab59ef204922dc44b9"
RUN_SHA = "2bc90926dd4cfe9e1501842c4876ed367249c79a6892c5952699321a05ecbcb8"
CONTROL_SHA = "416f5d0a4b4e8fa01cb5cc5b448172b7908f962dd0f828e60ed7448da5475a1f"
OUT = ROOT / "proofs/rh-energy-reduction.html"
BLOCK_SHA = "916950655fa389cb546810da5241246ec12dd9f70cecd8c17474232e0751598a"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def frac(value: str | int) -> Fraction:
    return Fraction(value)


def calculate(a: Fraction, p: Fraction, dap: Fraction, h: Fraction,
              e: Fraction, hp: Fraction, phi: Fraction) -> dict[str, Fraction]:
    product = a * p
    derivative = e * hp + 2 * phi * h
    lhs = dap - 2 * a * p * phi
    rhs = e * hp
    return {
        "product": product,
        "derivative": derivative,
        "cancelH": 2 * phi * h,
        "cancelAP": 2 * a * p * phi,
        "lhs": lhs,
        "rhs": rhs,
        "residual": lhs - rhs,
        "hprodResidual": product - h,
        "hdAPResidual": dap - derivative,
    }


def exact(value: Fraction) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def main() -> int:
    source_path = REPO / SOURCE_REL
    source_bytes = source_path.read_bytes()
    source = source_bytes.decode("utf-8")
    assert sha(source_path) == SOURCE_SHA
    assert len(source_bytes) == 1816
    theorem_bytes = b"".join(source_bytes.splitlines(keepends=True)[21:29])
    assert len(theorem_bytes) == 364
    assert hashlib.sha256(theorem_bytes).hexdigest() == BLOCK_SHA
    theorem_source = theorem_bytes.decode("utf-8")
    assert theorem_source.startswith("theorem energy_reduction {A P dAP H E h' φ' : ℝ}")
    assert "linear_combination -(2 * φ') * hprod" in theorem_source

    pin_path = ROOT / PIN_REL
    assert sha(pin_path) == PIN_SHA
    pin_lines = pin_path.read_text(encoding="utf-8").splitlines()
    assert pin_lines[0] == "KERNEL_EXPORT_BEGIN" and pin_lines[-1] == "KERNEL_EXPORT_END 1"
    records = [json.loads(line) for line in pin_lines if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == "energy_reduction" and rec["module"] == "EnergyReduction"
    assert rec["kind"] == "theorem" and not rec["isPrivate"] and not rec["isInternal"]
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert len(rec["typeDeps"]) == 18 and len(rec["proofDeps"]) == 127
    for dep in ("Eq.mpr", "congrArg", "Mathlib.Tactic.LinearCombination.eq_of_eq",
                "Mathlib.Tactic.LinearCombination.mul_const_eq",
                "Mathlib.Tactic.LinearCombination.eq_rearrange", "Mathlib.Tactic.Ring.of_eq"):
        assert dep in rec["proofDeps"]
    for dep in ("energy_reduction", "weighted_split", "RiemannHypothesis", "Real.exp", "Real.log", "deriv"):
        assert dep not in rec["proofDeps"]
    assert "sorryAx" not in rec["axioms"]

    ev = ROOT / EV_REL
    assert sha(ev / "source-record.json") == EVIDENCE_SHA
    assert sha(ev / "history-verification.json") == HISTORY_SHA
    evidence = json.loads((ev / "source-record.json").read_text(encoding="utf-8"))
    history = json.loads((ev / "history-verification.json").read_text(encoding="utf-8"))
    inputs = json.loads((ev / "reproduction-inputs.json").read_text(encoding="utf-8"))
    assert inputs["officialStatus"] == "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2"
    assert rec["elaboratedType"] == inputs["acceptance"]["elaboratedTypeExact"]
    assert evidence["recordsDeepEqual"] is True
    assert evidence["evidenceStatus"] == "FRESH_TWO_OFFICIAL_LEAN_COMPILES_KERNEL_EXPORT_AND_AXIOM_PROBES_PLUS_TWO_CONTROL_RUNS"
    assert evidence["record"]["elaboratedType"] == rec["elaboratedType"]
    assert evidence["theoremBlockSha256"] == BLOCK_SHA and evidence["theoremBlockBytes"] == 364
    assert evidence["targetOleanSha256BothRuns"] == "28e23428465b9cb83eec6838008745a370a9e4bd7d9e10001058d6eae4a55ec2"
    assert len(evidence["runs"]) == 2 and len(evidence["negativeControls"]["runs"]) == 2
    assert evidence["consumerScan"]["formalConsumerOrImportFound"] is False
    for run in ("run1", "run2"):
        report_path = ev / run / "reproduction.json"
        assert sha(report_path) == RUN_SHA
        report = json.loads(report_path.read_text(encoding="utf-8"))
        assert report["ok"] and report["recordEqualsPin"] and report["noSorryAx"]
        assert report["targetRecord"] == rec
        assert report["exitCodes"] == {"compile": 0, "kernelExport": 0, "axiomProbe": 0}
        control_path = ev / "negative-controls" / run / "reproduction.json"
        assert sha(control_path) == CONTROL_SHA
        control = json.loads(control_path.read_text(encoding="utf-8"))
        assert control["ok"] and control["contamination"]["whitelistRejected"]
        assert control["sorryControl"]["strictCompileRejected"]
        assert control["brokenTarget"]["strictCompileRejected"]
        assert len(control["counterexamples"]) == 3
    for name in ("AxiomProbe.lean", "compile.log", "kernel-export.raw.log", "axiom-probe.log", "target.jsonl", "reproduction.json"):
        assert (ev / "run1" / name).read_bytes() == (ev / "run2" / name).read_bytes()
    assert history["theoremBlockSha256"] == BLOCK_SHA and len(history["results"]) == 3
    for result in history["results"]:
        snapshot = ROOT / result["snapshot"]["path"]
        data = snapshot.read_bytes()
        assert sha(snapshot) == result["snapshot"]["sha256"] == SOURCE_SHA
        assert b"".join(data.splitlines(keepends=True)[21:29]) == theorem_bytes

    # Fixed exact-rational fixtures, frozen as mathematical implementation checks.
    fixtures = {
        "Standard": tuple(map(frac, ("2", "3", "167", "6", "5", "7", "11"))),
        "Negative Vorzeichen": tuple(map(frac, ("-2", "3", "-167", "-6", "5", "-7", "11"))),
        "Nullfall": tuple(map(frac, ("0", "0", "0", "0", "0", "0", "0"))),
        "Rationaler Fall": (frac("1/2"), frac(-4), frac(13), frac(-2), frac("5/4"), frac(8), frac("-3/4")),
        "hprod verletzt": tuple(map(frac, ("2", "3", "145", "5", "5", "7", "11"))),
        "hdAP verletzt": tuple(map(frac, ("2", "3", "166", "6", "5", "7", "11"))),
        "Koeffizient 3 statt 2": tuple(map(frac, ("1", "1", "4", "1", "1", "1", "1"))),
    }
    calculated = {name: calculate(*args) for name, args in fixtures.items()}
    for name in ("Standard", "Negative Vorzeichen", "Nullfall", "Rationaler Fall"):
        assert calculated[name]["hprodResidual"] == 0 and calculated[name]["hdAPResidual"] == 0
        assert calculated[name]["residual"] == 0 and calculated[name]["lhs"] == calculated[name]["rhs"]
    assert calculated["Standard"]["lhs"] == 35 and calculated["Standard"]["cancelH"] == 132
    assert calculated["Negative Vorzeichen"]["lhs"] == -35 and calculated["Negative Vorzeichen"]["cancelH"] == -132
    assert calculated["Rationaler Fall"]["lhs"] == 10 and calculated["Rationaler Fall"]["cancelH"] == 3
    assert calculated["hprod verletzt"]["hprodResidual"] == 1
    assert calculated["hprod verletzt"]["hdAPResidual"] == 0
    assert calculated["hprod verletzt"]["residual"] == -22
    assert calculated["hdAP verletzt"]["hprodResidual"] == 0
    assert calculated["hdAP verletzt"]["hdAPResidual"] == -1
    assert calculated["hdAP verletzt"]["residual"] == -1
    assert calculated["Koeffizient 3 statt 2"]["hdAPResidual"] == 1
    assert calculated["Koeffizient 3 statt 2"]["residual"] == 1

    rows = []
    for name, args in fixtures.items():
        got = calculated[name]
        applicable = got["hprodResidual"] == 0 and got["hdAPResidual"] == 0
        rows.append(
            "<tr><td>" + html.escape(name) + "</td><td>" + "; ".join(exact(x) for x in args) +
            "</td><td>" + exact(got["hprodResidual"]) + "</td><td>" + exact(got["hdAPResidual"]) +
            "</td><td>" + exact(got["lhs"]) + "</td><td>" + exact(got["rhs"]) +
            "</td><td>" + exact(got["residual"]) + "</td><td>" + str(applicable).lower() + "</td></tr>"
        )
    examples_html = "".join(rows)
    type_deps = "".join(f"<li><code>{html.escape(dep)}</code></li>" for dep in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(dep)}</code></li>" for dep in rec["proofDeps"])

    replacements = {
        "@@ID@@": ID,
        "@@SOURCE_SHA@@": SOURCE_SHA,
        "@@SOURCE_REL@@": SOURCE_REL,
        "@@COMMIT@@": COMMIT,
        "@@EV@@": EV_REL,
        "@@PIN_SHA@@": PIN_SHA,
        "@@BLOCK_SHA@@": BLOCK_SHA,
        "@@ELABORATED@@": html.escape(rec["elaboratedType"]),
        "@@TYPE_DEPS@@": type_deps,
        "@@PROOF_DEPS@@": proof_deps,
        "@@SOURCE_BYTES@@": str(len(source_bytes)),
        "@@SOURCE_HTML@@": html.escape(source),
        "@@THEOREM_HTML@@": html.escape(theorem_source),
        "@@LEAN_VERSION@@": html.escape(evidence["leanVersion"]),
        "@@MATHLIB@@": evidence["mathlibRevision"],
        "@@EXAMPLES@@": examples_html,
        "@@EVIDENCE_SHA@@": EVIDENCE_SHA,
        "@@HISTORY_SHA@@": HISTORY_SHA,
        "@@RUN_SHA@@": RUN_SHA,
        "@@CONTROL_SHA@@": CONTROL_SHA,
        "@@OLEAN_SHA@@": evidence["targetOleanSha256BothRuns"],
    }
    page = r"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico"><title>energy_reduction – exakte algebraische Kürzung des Energie-Residuums</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html#id=@@ID@@">Proof Atlas: @@ID@@</a> · <a href="../index.html">Portal-Übersicht</a> · <a href="../theory.html">Theory</a> · <a href="../evidence.html">Evidence</a> · <a href="../reproducibility.html">Reproduce</a></nav>
<header id="theorem-detail"><span class="badge">ZWEI FRISCHE OFFIZIELE LEAN-LÄUFE · NUR DIESE DEKLARATION</span>
<h1><code>energy_reduction</code></h1>
<p class="muted">Individuelle deutsche und englische Forschungsseite · beweise@<code>0bf3722</code> · <code>eigen/riemann/lean-bridge/EnergyReduction.lean:22–29</code><br>
Quell-SHA-256: <code>@@SOURCE_SHA@@</code> · Deklarations-ID: <code>@@ID@@</code><br>
Permanente Ziel-URL: <code>https://error-wtf.github.io/ssz-research-portal/proofs/rh-energy-reduction.html</code></p>
<p><a href="https://github.com/error-wtf/beweise/blob/@@COMMIT@@/@@SOURCE_REL@@#L22-L29">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/energy_reduction.jsonl">Kernel-Pin</a> · <a href="../@@EV@@/source-record.json">Formale Evidenz</a> · <a href="../@@EV@@/negative-controls/run1/reproduction.json">Negativkontrollen</a> · <a href="../@@EV@@/history-verification.json">Historienvergleich</a></p></header>

<section><h2>1. Frage, Bedeutung und exakte Aussage</h2><div class="panel">
<p><strong>Welche Frage beantwortet der Satz?</strong> Wenn zwei algebraische Ableitungsinformationen bereits als Gleichungen vorliegen, hebt sich der gemischte Term \(2\varphi'H\) im Residuum exakt gegen \(2AP\varphi'\) auf. Übrig bleibt \(Eh'\).</p>
<p><strong>Warum ist das relevant?</strong> Im Modulkontext ist dies der algebraische Kern einer Energie-Rechnung: Ein scheinbar von \(A,P,H,\varphi'\) abhängiger Residuumsterm wird auf einen einzigen Term reduziert. Die Seite zeigt diese Kürzung direkt und interaktiv, statt nur Lean-Zeilen weiterzuschalten.</p>
<p>Für beliebige reelle \(A,P,dAP,H,E,h',\varphi'\) gelten unter den beiden Voraussetzungen</p>
<p class="formula">\[AP=H,\qquad dAP=Eh'+2\varphi'H\]</p>
<p class="formula">\[dAP-2AP\varphi'=Eh'.\]</p>
<p><strong>Mathematische Schwierigkeit:</strong> Es gibt keine Analysis- oder Ordnungsschranke zu beweisen. Die gesamte Aussage ist eine Identität in einem kommutativen Ring; über \(\mathbb R\) genügen Assoziativität, Kommutativität und Distributivität. Es gibt keine Division und keine Nebenbedingung \(H\ne0\) oder \(\Phi''\ne0\) im formalen Satz.</p>
<h3>Originalaussage (Zeilen 22–25)</h3><pre>theorem energy_reduction {A P dAP H E h' φ' : ℝ}
    (hprod : A * P = H)
    (hdAP : dAP = E * h' + 2 * φ' * H) :
    dAP - 2 * A * P * φ' = E * h' := by</pre>
<h3>Elaborierter Kernel-Typ (trustLevel 0, Normalform)</h3><pre>@@ELABORATED@@</pre>
<ul class="checklist"><li><code>hprod</code>: \(AP=H\). Diese Gleichung wird im zweiten <code>calc</code>-Schritt verwendet.</li><li><code>hdAP</code>: \(dAP=Eh'+2\varphi'H\). Diese Gleichung wird im ersten Schritt umgeschrieben.</li><li><strong>Beide sind Voraussetzungen, keine auf dieser Seite hergeleiteten Ableitungssätze.</strong> Die informelle Bedeutung als Produkt- oder Kettenregel ist nicht Teil des formalen Beweises.</li></ul>
<p><strong>Funktion im Gesamtprojekt:</strong> Vier getrackte <code>LyapunovEntries.lean</code>-Fassungen erwähnen <code>EnergyReduction.lean</code> nur im Kommentar als Hypothesen-Schnittstelle. Der gepinnte Scan fand keinen formalen Import oder Theorem-Consumer außerhalb der <code>EnergyReduction.lean</code>-Dateien. Das ist eine begrenzte HEAD-Suchlauf, kein Beweis über externe Repositories oder die gesamte Historie. Aus diesem Lemma folgt weder RH noch ein M1/T09- oder SSZ-Ergebnis.</p>
</div></section>

<section id="visualization"><h2>2. Interaktives mathematisches Labor</h2><div class="panel" id="lab-panel" data-active-step="0">
<p>Verändere \(A,P,dAP,H,E,h',\varphi'\) unabhängig. Das Labor berechnet aus denselben Eingaben \(AP-H\), \(dAP-(Eh'+2\varphi'H)\), die Kürzungsterme \(2\varphi'H\) und \(2AP\varphi'\), beide Seiten der Konklusion und deren Differenz. Zahleneingaben erlauben bewusst verletzte Hypothesen und nicht endliche Werte.</p>
<div class="controls"><label>A <input id="energy-a" type="number" step="any" value="2"></label>
<label>P <input id="energy-p" type="number" step="any" value="3"></label>
<label>dAP <input id="energy-dap" type="number" step="any" value="167"></label>
<label>H <input id="energy-h" type="number" step="any" value="6"></label></div>
<div class="controls"><label>E <input id="energy-e" type="number" step="any" value="5"></label>
<label>h′ <input id="energy-hp" type="number" step="any" value="7"></label>
<label>φ′ (Zahl) <input id="energy-phi" type="number" step="any" value="11"></label>
<label>φ′ (Slider) <input id="energy-phi-slider" type="range" min="-20" max="20" step="0.001" value="11"></label></div>
<div class="controls"><button data-energy-preset="standard">Standard</button><button data-energy-preset="negative">Negative Vorzeichen</button><button data-energy-preset="zero">Nullfall</button><button data-energy-preset="fraction">Rational</button><button data-energy-preset="brokenProduct">hprod verletzt</button><button data-energy-preset="brokenDerivative">hdAP verletzt</button><button data-energy-preset="alteredCoefficient">Koeffizient 3</button><button data-energy-preset="invalid">Nicht endlich</button></div>
<p><span id="energy-applicability" class="badge">numerischer Hypothesenstatus</span> <span id="energy-conclusion" class="badge">Schlussresiduum</span></p>
<ul class="checklist"><li>hprod: \(AP-H=0\): <strong id="energy-hprod">–</strong> · Residuum <code id="energy-hprod-residual">–</code></li><li>hdAP: \(dAP-(Eh'+2\varphi'H)=0\): <strong id="energy-hdap">–</strong> · Residuum <code id="energy-hdap-residual">–</code></li></ul>
<div class="grid"><div class="panel"><h3>Voraussetzungen und Kürzungsterme</h3><p>\(AP=\) <span id="energy-product">–</span> · \(Eh'+2\varphi'H=\) <span id="energy-derivative">–</span></p><p class="formula">T_H=2φ′H=<span id="energy-cancel-h">–</span></p><p class="formula">T_AP=2APφ′=<span id="energy-cancel-ap">–</span></p><p>Differenz der Kürzungsterme: <span id="energy-cancel-difference">–</span></p></div>
<div class="panel"><h3>Konklusion und Residuum</h3><p class="formula">L=dAP−2APφ′=<span id="energy-lhs">–</span></p><p class="formula">R=Eh′=<span id="energy-rhs">–</span></p><p class="formula">L−R=<span id="energy-residual">–</span></p><p>Bei erfüllten Hypothesen ist dieses Residuum exakt null. Die numerische Anzeige verwendet nur zur Gleitkomma-Darstellung eine Toleranz von \(10^{-12}\).</p></div></div>
<svg id="energy-plot" viewBox="0 0 760 300" role="img" aria-label="Partielle Residuenfunktion und Nullinie">
<text x="20" y="22" class="label">R(x)=dAP−2APx−Eh′ bei festen übrigen Eingaben; Punkt bei x=φ′; horizontale Nulllinie</text>
<line id="energy-axis-x" x1="65" y1="255" x2="735" y2="255" stroke="#8ea4c7"/><line id="energy-axis-y" x1="65" y1="35" x2="65" y2="255" stroke="#8ea4c7"/>
<line id="energy-zero-line" x1="65" y1="145" x2="735" y2="145" stroke="#7ee2a8" stroke-width="2" stroke-dasharray="6 4"/>
<path id="energy-residual-line" fill="none" stroke="#78dce8" stroke-width="3" d=""/>
<line id="energy-current-line" x1="0" y1="35" x2="0" y2="255" stroke="#ffcc66" stroke-width="2"/>
<circle id="energy-current-point" cx="0" cy="0" r="7" fill="#ffcc66"/>
<text id="energy-plot-label" x="75" y="280" class="label">–</text></svg>
<div class="grid"><div class="panel"><h3>Betragsskala der Kürzungsterme</h3><svg viewBox="0 0 600 100" role="img" aria-label="Beträge der beiden Kürzungsterme"><text x="5" y="25" class="label">|2φ′H|</text><rect id="energy-bar-h" x="120" y="10" width="0" height="22" fill="#78dce8"/><text x="5" y="70" class="label">|2APφ′|</text><rect id="energy-bar-ap" x="120" y="55" width="0" height="22" fill="#ffcc66"/></svg><p id="energy-bar-label" class="small">–</p></div>
<pre id="energy-calc" class="viz-output"></pre></div>
<p class="small"><strong>Lesart der Grafik:</strong> Die partielle Residuenfunktion variiert nur \(x\) bei festen übrigen Eingaben. Sie ist eine Veranschaulichung, kein quantifizierter Beweis und keine Behauptung, dass hdAP für alle \(x\) gelten würde. Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: hdAP</span> · <span id="lab-step-note">Ableitungsvoraussetzung</span></p>
</div></section>

<section id="proof-player" class="energy-player" tabindex="0"><h2>3. Vollständige Herleitung mit Proof Player (3 didaktische Schritte)</h2><div class="panel">
<p class="small muted"><strong>Ehrlichkeitsvermerk:</strong> Diese drei Schritte entsprechen genau den drei <code>calc</code>-Zeilen 27–29. Sie sind <strong>keine</strong> angeblich aus einem Lean-InfoTree exportierten <code>goalsBefore</code>/<code>goalsAfter</code>; ein solcher Export liegt nicht vor. Formel, Erklärung, Operation, Parameterstatus, Grafik und Originalcode werden synchronisiert.</p>
<details><summary>Voraussetzungen und Definitionen einblenden</summary><p><code>hprod</code> ist \(AP=H\), <code>hdAP</code> ist \(dAP=Eh'+2\varphi'H\). <code>dAP</code> ist im formalen Satz nur ein reeller Variablenname; die Seite setzt keine Ableitung voraus oder beweist eine. <a href="https://github.com/error-wtf/beweise/blob/@@COMMIT@@/@@SOURCE_REL@@#L22-L29">Quelle Zeilen 22–29</a>.</p></details>
<div class="controls"><button id="energy-prev">◀ Zurück</button><button id="energy-next">Weiter ▶</button><button id="energy-play">Automatisch ▶</button><button id="energy-pause">Pause ⏸</button><button id="energy-restart">↺ Neustart</button><button id="energy-fullscreen">Vollbild</button><label>Tempo <input id="energy-speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="energy-step-count"></span></div>
<div class="controls" aria-label="Direkte Schrittauswahl"><button data-energy-step="0">1 rw hdAP</button><button data-energy-step="1">2 linear_combination hprod</button><button data-energy-step="2">3 ring</button></div>
<input id="energy-timeline" type="range" min="0" max="2" value="0" aria-label="Beweisschritt-Zeitleiste">
<article class="step active energy-step" data-formula="Schritt 1: rw [hdAP] – dAP ersetzen"><h3>1. <code>rw [hdAP]</code>: die Ableitungsvoraussetzung einsetzen</h3><p class="formula">\[dAP-2AP\varphi'=(Eh'+2\varphi'H)-2AP\varphi'.\]</p><p>Die Umschreiberegel ersetzt \(dAP\) durch die rechte Seite von hdAP. Noch wird hprod nicht benutzt; die beiden gemischten Terme sind sichtbar, aber noch nicht zur Kürzung gebracht.</p><pre>    dAP - 2 * A * P * φ' = (E * h' + 2 * φ' * H) - 2 * A * P * φ' := by rw [hdAP]</pre></article>
<article class="step energy-step" data-formula="Schritt 2: linear_combination −(2φ′)·hprod"><h3>2. <code>linear_combination -(2 * φ') * hprod</code>: hprod einsetzen</h3><p class="formula">\[(Eh'+2\varphi'H)-2AP\varphi'=Eh'+2\varphi'H-2H\varphi'.\]</p><p>Multiplikation von \(AP=H\) mit \(-2\varphi'\) liefert \(-2\varphi'(AP-H)=0\). <code>linear_combination</code> kombiniert diese Nullgleichung mit der Zielgleichung; die verbleibende ringförmige Identität wird von der Taktik geschlossen. Live-Bezug: \(T_H\) und \(T_AP\) sowie ihr Residuenstatus.</p><pre>    _ = E * h' + 2 * φ' * H - 2 * H * φ' := by linear_combination -(2 * φ') * hprod</pre>
<details><summary>Unabhängige algebraische Gegenrechnung</summary><p>Die Zieldifferenz ist \(-2AP\varphi'+2H\varphi'=-(2\varphi')(AP-H)\). Wegen hprod ist \(AP-H=0\), also verschwindet die Differenz. Dies erklärt die Taktik, ist aber kein zusätzliches formales Zwischenziel.</p></details></article>
<article class="step energy-step" data-formula="Schritt 3: ring – Kommutativität und Nulldifferenz"><h3>3. <code>ring</code>: die gemischten Terme kürzen</h3><p class="formula">\[Eh'+2\varphi'H-2H\varphi'=Eh'.\]</p><p>In \(\mathbb R\) gilt \(\varphi'H=H\varphi'\). Daher ist \(2\varphi'H-2H\varphi'=0\). <code>ring</code> beweist diese polynomielle Identität ohne weitere Voraussetzung. Live-Bezug: Nulllinie und Schlussresiduum \(L-R\).</p><pre>    _ = E * h' := by ring</pre></article>
</div></section>

<section><h2>4. Exakt berechnete Beispiele und Grenzfälle</h2><div class="panel">
<p>Die Tabelle wurde beim Bau mit exakter rationaler Arithmetik (<code>Fraction</code>) berechnet und durch Assertions gepinnt. Spalten nach den sieben semikolongetrennten Eingaben \(A,P,dAP,H,E,h',\varphi'\): hprod-Residuum, hdAP-Residuum, linke Seite \(L\), rechte Seite \(R\), \(L-R\), und ob beide Hypothesen exakt erfüllt sind.</p>
<table><thead><tr><th>Fall</th><th>A,P,dAP,H,E,h′,φ′</th><th>AP−H</th><th>hdAP-Res.</th><th>L</th><th>R</th><th>L−R</th><th>anwendbar</th></tr></thead><tbody>@@EXAMPLES@@</tbody></table>
<div class="grid"><div class="panel"><h3>Vorzeichen und Null sind keine Ausnahmen</h3><p>Der Satz verlangt keine Positivität. Im negativen Fixture ist \(L=R=-35\), im Nullfall \(L=R=0\), im rationalen Fixture \(L=R=10\). Die Kürzung gilt auch für negative und gebrochene reelle Werte.</p></div><div class="panel"><h3>Verletzte Hypothesen sind keine Original-Gegenbeispiele</h3><p>Bei „hprod verletzt“ ist hdAP weiterhin exakt erfüllt, aber \(L-R=-22\). Bei „hdAP verletzt“ ist hprod erfüllt, aber \(L-R=-1\). Diese Fälle zeigen die Notwendigkeit der jeweiligen Voraussetzung für die verallgemeinerte Aussage; sie widerlegen nicht das Theorem mit beiden Voraussetzungen.</p></div></div>
<p><strong>Grenzfälle:</strong> Für \(A=P=H=E=h'=\varphi'=0\) sind beide Hypothesen und die Konklusion trivial erfüllt. Große Beträge können im Browser Gleitkomma-Rundung oder Overflow erzeugen; dann wird der numerische Status als nicht endlich beziehungsweise toleranzabhängig gekennzeichnet. Eine numerische Null ist kein Ersatz für die exakte Ringherleitung.</p>
</div></section>

<section><h2>5. Tatsächliche Gegenbeispiele zu abgeschwächten Aussagen</h2><div class="panel">
<p>Es wird <strong>kein Gegenbeispiel zum Originaltheorem</strong> behauptet. Drei separate, frisch kompilierte Lean-Kontrolltheoreme beweisen dagegen die Notwendigkeit der Voraussetzungen für verallgemeinerte oder veränderte Aussagen:</p>
<ol><li><strong>Ohne hprod:</strong> \(A=2,P=1,dAP=3,H=1,E=h'=\varphi'=1\). Es gilt hdAP \(3=1+2\), aber die Konklusion würde \(-1=1\) behaupten.</li><li><strong>Ohne hdAP:</strong> \(A=P=H=E=h'=\varphi'=0,dAP=1\). Es gilt hprod \(0=0\), aber die Konklusion würde \(1=0\) behaupten.</li><li><strong>Koeffizient 3 statt 2:</strong> \(A=P=H=E=h'=\varphi'=1,dAP=4\). Es gelten hprod und die veränderte Gleichung \(4=1+3\), aber die ursprüngliche Konklusion würde \(2=1\) behaupten.</li></ol>
<p>Die Kontrollquelle liegt unter <a href="../@@EV@@/negative-controls/Counterexamples.lean">Counterexamples.lean</a>. Zwei offizielle Kontrolläufe sind byte-identisch. Zusätzlich wurde ein isoliertes Axiom <code>energyReductionArchiveContamination</code> vom Axiom-Audit sichtbar gemacht und abgelehnt; ein <code>sorry</code>-Modul und eine Mutation des hdAP-Koeffizienten scheiterten am strikten Compile. Diese absichtlich fehlerhaften Module werden niemals vom Zielmodul importiert. Belege: <a href="../@@EV@@/negative-controls/run1/reproduction.json">controls run1</a>, <a href="../@@EV@@/negative-controls/run2/reproduction.json">run2</a>, SHA-256 <code>@@CONTROL_SHA@@</code>.</p>
</div></section>

<section><h2>6. Formale Verifikation, Abhängigkeiten und Axiome</h2><div class="panel">
<p><strong>Evidence-Status:</strong> Zwei offizielle frische Coordinator-Prozesse kompilierten die unveränderte Zieldatei jeweils in einem neuen temporären Verzeichnis mit <code>-DwarningAsError=true</code>, exportierten die Lean-Umgebung mit <code>trustLevel 0</code> und führten eine target-first Axiomprobe für beide Modultheoreme aus. Alle sechs verglichenen Textartefakte und der Ziel-olean-Hash sind byte-identisch. Das ist <strong>kein Nanoda-Replay</strong> und keine externe Drittprüfung.</p>
<table><tr><th>Prüfung</th><th>Tatsächlicher Beleg und Grenze</th></tr>
<tr><td>Quellrevision</td><td><code>@@COMMIT@@</code>, Datei <code>@@SOURCE_REL@@</code>, 1.816 Bytes, SHA-256 <code>@@SOURCE_SHA@@</code>; Theoremblock Zeilen 22–29: 364 Bytes, SHA-256 <code>@@BLOCK_SHA@@</code>.</td></tr>
<tr><td>Fixed Inputs</td><td><a href="../@@EV@@/reproduction-inputs.json">reproduction-inputs.json</a>; Preliminary-Lauf nur zur Pin-Erstellung, danach exakter Kerneltyp, 18 typeDeps/127 proofDeps, erforderliche Ring-/LinearCombination-Komponenten und verbotene Self-/Sibling-/RH-Abhängigkeiten vor run1/run2 eingefroren. <strong>Preliminary-Grenze:</strong> <code>recordEqualsPin:false</code> und <code>versionedKernelPin:null</code> sind dort erwartet, weil der Pin erst danach versioniert wurde; beide offiziellen Läufe haben <code>recordEqualsPin:true</code>.</td></tr>
<tr><td>Kernel-Record</td><td><a href="../data/proof-atlas/kernel-exports/energy_reduction.jsonl">energy_reduction.jsonl</a>, SHA-256 <code>@@PIN_SHA@@</code>; trustLevel-0-Normalform; beide Zielrecords deep-gleich mit dem Pin.</td></tr>
<tr><td>Offizielle Läufe</td><td><a href="../@@EV@@/run1/reproduction.json">run1</a> und <a href="../@@EV@@/run2/reproduction.json">run2</a>, jeweils Report-SHA-256 <code>@@RUN_SHA@@</code>; Exit-Codes Compile/Export/Axiomprobe jeweils 0; gemeinsamer Ziel-olean-SHA-256 <code>@@OLEAN_SHA@@</code>.</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; kein <code>sorryAx</code>. Die Probe umfasst <code>energy_reduction</code> und <code>weighted_split</code>, target-first.</td></tr>
<tr><td>Toolchain</td><td>@@LEAN_VERSION@@<br>Mathlib-Revision <code>@@MATHLIB@@</code>; alle neun Paketrevisionen stehen in den Fixed Inputs und im Evidence-Record.</td></tr>
<tr><td>Evidenzbindung</td><td><a href="../@@EV@@/source-record.json">source-record.json</a>, SHA-256 <code>@@EVIDENCE_SHA@@</code>. Ein technischer erster Summary-Lauf scheiterte an einer Pfadnormalisierung und ist als <a href="../@@EV@@/finalize-attempt-01.json">finalize-attempt-01.json</a> erhalten; er veränderte keine Official-Run-Artefakte.</td></tr>
<tr><td>Nicht behauptet</td><td>Kein Nanoda-Replay, kein Gesamt-Repository-Build, keine externe Drittprüfung, kein Lean-InfoTree-Export, keine Herleitung von hprod/hdAP und keine öffentliche Verifikation vor dem separaten Deployment-Schritt.</td></tr></table>
<p><strong>Antizirkularität:</strong> Weder <code>energy_reduction</code> noch <code>weighted_split</code>, <code>RiemannHypothesis</code>, <code>Real.exp</code>, <code>Real.log</code> oder <code>deriv</code> ist eine direkte proofDep. Unter den 127 proofDeps sind unter anderem <code>Eq.mpr</code>, <code>congrArg</code>, <code>Mathlib.Tactic.LinearCombination.eq_of_eq</code>, <code>mul_const_eq</code>, <code>eq_rearrange</code> und <code>Mathlib.Tactic.Ring.of_eq</code>. Das beweist die Abwesenheit dieser direkten Abhängigkeiten im exportierten Term, nicht automatisch jede denkbare informelle Zirkularität; die mathematische Herleitung wurde deshalb separat read-only geprüft.</p>
<details><summary>typeDeps (18 Einträge, vollständig)</summary><ul>@@TYPE_DEPS@@</ul></details>
<details><summary>proofDeps (127 Einträge, vollständig)</summary><ul>@@PROOF_DEPS@@</ul></details>
</div></section>

<section><h2>7. Vollständiger Original-Lean-Code</h2><div class="panel">
<p>Die gesamte Datei ist byte-exakt aus der gepinnten Quelle eingebettet. Der Zielblock ist zusätzlich oben und im Proof Player zeilengetreu sichtbar; Modul-Doku und <code>weighted_split</code> bleiben zur transparenten Herkunft erhalten.</p>
<details><summary>Theoremblock Zeilen 22–29</summary><pre>@@THEOREM_HTML@@</pre></details>
<details><summary>Gesamte EnergyReduction.lean (@@SOURCE_BYTES@@ Bytes)</summary><pre>@@SOURCE_HTML@@</pre></details>
</div></section>

<section><h2>8. Wissenschaftliche Gültigkeitsgrenzen und historische Entwicklung</h2><div class="panel">
<ul><li><strong>Bewiesen:</strong> genau die reelle algebraische Implikation aus hprod und hdAP auf \(dAP-2AP\varphi'=Eh'\).</li><li><strong>Nicht bewiesen:</strong> die Existenz oder Werte von Ableitungen, die Produkt-/Kettenregel, die Wohldefiniertheit eines informellen \(a_h=h e^{2\Phi}/\Phi''\), insbesondere \(\Phi''\ne0\), analytische Grenz- oder Zertifikatsaussagen und die physikalische Interpretation einer Energie.</li><li><strong>Keine Übertragungsbehauptung:</strong> Das Lemma beweist keine Nullstellenlokalisierung, keine RH, kein M1/T09-Ziel und keine SSZ-Dynamik. Andere Kopien-IDs bleiben separate offene Kurationsverpflichtungen.</li></ul>
<p>Der 364-Byte-Theoremblock ist in drei per <code>git show</code> erzeugten Snapshots byte-identisch: <code>44bb88e</code> unter <strong>projekte/mathverify/Mathverify/EnergyReduction.lean</strong>, <code>7b90f3a</code> und HEAD unter <strong>eigen/riemann/lean-bridge/EnergyReduction.lean</strong>. Der frühere Pfad wird nicht als früherer lean-bridge-Pfad ausgegeben. Details: <a href="../@@EV@@/history-verification.json">history-verification.json</a>, SHA-256 <code>@@HISTORY_SHA@@</code>. Andere historische Fassungen mit abweichenden Bytes werden dadurch nicht ausgeschlossen oder mitverifiziert.</p>
<p><strong>Verwandte Deklaration:</strong> <a href="../proof-atlas.html#id=weighted_split-59b5a4963b"><code>weighted_split</code></a> steht in derselben Datei, ist aber keine proofDep von <code>energy_reduction</code> und besitzt hier keine mitabgeschlossene Einzelseite. Die kommentarische Schnittstelle in <code>LyapunovEntries.lean</code> ist keine formale Abhängigkeit.</p>
</div></section>

<section><h2>9. English documentation (mathematically equivalent)</h2><div class="panel">
<h3>Statement and role</h3><p>For arbitrary real \(A,P,dAP,H,E,h',\varphi'\), assume \(AP=H\) and \(dAP=Eh'+2\varphi'H\). Then \(dAP-2AP\varphi'=Eh'\). This is a purely algebraic cancellation identity in a commutative ring. Both equations are hypotheses: no derivative, product rule, chain rule, nonzero denominator, energy bound, RH statement, M1/T09 result, or SSZ dynamics is derived.</p>
<h3>Complete derivation</h3><ol><li><code>rw [hdAP]</code> replaces \(dAP\), giving \((Eh'+2\varphi'H)-2AP\varphi'\).</li><li><code>linear_combination -(2 * φ') * hprod</code> uses \(-2\varphi'(AP-H)=0\) to replace \(2AP\varphi'\) by \(2H\varphi'\), yielding \(Eh'+2\varphi'H-2H\varphi'\).</li><li><code>ring</code> uses commutativity \(\varphi'H=H\varphi'\), so the two mixed terms cancel and \(Eh'\) remains.</li></ol>
<h3>Interactive laboratory and player</h3><p>Seven independent numeric inputs recompute both hypothesis residuals, \(2\varphi'H\), \(2AP\varphi'\), both conclusion sides, and their difference. Presets cover ordinary, negative, zero, rational, hprod-violating, hdAP-violating, altered-coefficient, and nonfinite cases. The SVG shows the partial residual function \(R(x)=dAP-2APx-Eh'\) at fixed remaining inputs, its zero line, and the current point; it does not claim hdAP for every \(x\). Floating-point comparisons display a \(10^{-12}\) tolerance and are not proofs.</p>
<p>The three-step player provides previous/next, direct selection, automatic play, pause, restart, speed, timeline, fullscreen, keyboard arrows/space/R, and touch-operable buttons. It synchronizes formula, explanation, operation, live hypothesis status, SVG emphasis, and exact Lean excerpts. These are didactic steps over lines 27–29, not fabricated InfoTree goals.</p>
<h3>Examples, counterexamples, and limits</h3><p>Exact rational builder fixtures give \(L=R=35\) in the standard case, \(-35\) with negative signs, \(0\) in the zero case, and \(10\) in the rational case. Separate Lean controls prove counterexamples when hprod is removed, hdAP is removed, or coefficient 2 is changed to 3. They are not counterexamples to the original theorem. No counterexample under both original hypotheses is claimed.</p>
<h3>Formal evidence</h3><p>Two fresh official Lean 4.35.0-rc4 processes produced byte-identical compile, export, axiom-probe, target-pin, and report artifacts and the same target olean hash. The trustLevel-0 record has 18 typeDeps, 127 proofDeps, and exactly <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>. Two control runs detected an injected axiom and rejected <code>sorry</code> and a mutated hypothesis. Mathlib revision is <code>@@MATHLIB@@</code>. No Nanoda replay, whole-repository build, external third-party review, InfoTree export, analytic premise derivation, RH progress, or pre-deployment public verification is claimed.</p>
</div></section>
</main><script>
(function(){
'use strict';
var parameterIds=['energy-a','energy-p','energy-dap','energy-h','energy-e','energy-hp','energy-phi'];
var presets={
 standard:{v:[2,3,167,6,5,7,11]},
 negative:{v:[-2,3,-167,-6,5,-7,11]},
 zero:{v:[0,0,0,0,0,0,0]},
 fraction:{v:[.5,-4,13,-2,1.25,8,-.75]},
 brokenProduct:{v:[2,3,145,5,5,7,11]},
 brokenDerivative:{v:[2,3,166,6,5,7,11]},
 alteredCoefficient:{v:[1,1,4,1,1,1,1]},
 invalid:{v:['',3,167,6,5,7,11]}
};
var stepNotes=['Ableitungsvoraussetzung hdAP','Kürzungsterme und hprod','Nulllinie und Schlussresiduum'];
var currentStep=0,timer=null;
function el(id){return document.getElementById(id);}
function num(id){var raw=el(id).value.trim();return raw===''?NaN:Number(raw);}
function finite(x){return typeof x==='number'&&Number.isFinite(x);}
function fmt(x){if(!finite(x))return String(x);if(x===0)return '0';var a=Math.abs(x);if(a>=1e7||a<1e-5)return x.toExponential(10);return x.toFixed(12).replace(/0+$/,'').replace(/\.$/,'');}
function status(id,ok,yes,no){var node=el(id);node.textContent=ok?yes:no;node.classList.toggle('ok',ok);node.classList.toggle('bad',!ok);}
function close(a,b){var tolerance=1e-12*Math.max(1,Math.abs(a),Math.abs(b));return Math.abs(a-b)<=tolerance;}
function setLine(id,x1,y1,x2,y2){var n=el(id);n.setAttribute('x1',x1);n.setAttribute('y1',y1);n.setAttribute('x2',x2);n.setAttribute('y2',y2);}
function values(){
 var a=num('energy-a'),p=num('energy-p'),dap=num('energy-dap'),h=num('energy-h'),e=num('energy-e'),hp=num('energy-hp'),phi=num('energy-phi');
 var product=a*p,derivative=e*hp+2*phi*h,cancelH=2*phi*h,cancelAP=2*a*p*phi,lhs=dap-2*a*p*phi,rhs=e*hp;
 return {a:a,p:p,dap:dap,h:h,e:e,hp:hp,phi:phi,product:product,derivative:derivative,cancelH:cancelH,cancelAP:cancelAP,lhs:lhs,rhs:rhs,residual:lhs-rhs,hprodResidual:product-h,hdapResidual:dap-derivative};
}
function updatePlot(v){
 var curve=el('energy-residual-line'),point=el('energy-current-point'),all=[v.a,v.p,v.dap,v.h,v.e,v.hp,v.phi,v.residual];
 if(!all.every(finite)){curve.setAttribute('d','');point.setAttribute('r','0');el('energy-plot-label').textContent='Keine endliche reelle Grafik für diese Eingaben; numerisches Theorem nicht anwendbar.';return;}
 var radius=Math.max(1,Math.abs(v.phi)*.5),lo=v.phi-radius,hi=v.phi+radius;
 function residual(x){return v.dap-2*v.a*v.p*x-v.e*v.hp;}
 var samples=[],i,x,y;for(i=0;i<=80;i++){x=lo+(hi-lo)*i/80;y=residual(x);if(finite(y))samples.push(y);}
 samples.push(0,v.residual);var ymin=Math.min.apply(null,samples),ymax=Math.max.apply(null,samples);if(ymax===ymin){ymax=ymin+1;ymin=ymin-1;}
 function X(x){return 65+(x-lo)/(hi-lo)*670;}function Y(y){return 255-(y-ymin)/(ymax-ymin)*220;}
 var d='';for(i=0;i<=80;i++){x=lo+(hi-lo)*i/80;y=residual(x);if(!finite(y))continue;d+=(d?' L':'M')+X(x).toFixed(2)+' '+Y(y).toFixed(2);}curve.setAttribute('d',d);
 setLine('energy-zero-line',65,Y(0),735,Y(0));setLine('energy-current-line',X(v.phi),35,X(v.phi),255);point.setAttribute('cx',X(v.phi));point.setAttribute('cy',Y(v.residual));point.setAttribute('r','7');
 el('energy-plot-label').textContent='x∈['+fmt(lo)+','+fmt(hi)+'] · R(x)∈['+fmt(ymin)+','+fmt(ymax)+'] · aktuelles R(φ′)='+fmt(v.residual)+' · partielle Grafik, kein Quantorenbeweis';
}
function updateBars(v){
 var scale=Math.max(Math.abs(v.cancelH),Math.abs(v.cancelAP),1e-312),w1=finite(scale)?Math.min(450,450*Math.abs(v.cancelH)/scale):0,w2=finite(scale)?Math.min(450,450*Math.abs(v.cancelAP)/scale):0;
 el('energy-bar-h').setAttribute('width',finite(w1)?w1:0);el('energy-bar-ap').setAttribute('width',finite(w2)?w2:0);
 el('energy-bar-label').textContent='Balkenlängen zeigen Beträge relativ zum größeren Term; Vorzeichen stehen in den Zahlenwerten. T_H='+fmt(v.cancelH)+' · T_AP='+fmt(v.cancelAP)+' · T_H−T_AP='+fmt(v.cancelH-v.cancelAP);
}
function update(){
 var v=values(),phiSlider=el('energy-phi-slider');
 if(finite(v.phi)){phiSlider.disabled=false;phiSlider.min=String(Math.min(-20,v.phi));phiSlider.max=String(Math.max(20,v.phi));phiSlider.value=String(v.phi);}else{phiSlider.disabled=true;phiSlider.value='0';}
 var allFinite=[v.a,v.p,v.dap,v.h,v.e,v.hp,v.phi,v.product,v.derivative,v.cancelH,v.cancelAP,v.lhs,v.rhs,v.residual,v.hprodResidual,v.hdapResidual].every(finite);
 var hprod=allFinite&&close(v.hprodResidual,0),hdap=allFinite&&close(v.hdapResidual,0),applicable=hprod&&hdap,residualZero=allFinite&&close(v.residual,0);
 status('energy-hprod',hprod,'numerisch erfüllt','verletzt / nicht endlich');status('energy-hdap',hdap,'numerisch erfüllt','verletzt / nicht endlich');
 status('energy-applicability',applicable,'Beide Hypothesen numerisch erfüllt – Theorem anwendbar','Mindestens eine Hypothese verletzt – Theorem nicht anwendbar');
 if(applicable&&residualZero){status('energy-conclusion',true,'L=R numerisch bestätigt (kein neuer Formalbeweis)','');}
 else if(applicable){status('energy-conclusion',false,'','Numerischer Grenzfall – exakte Prüfung erforderlich');}
 else{status('energy-conclusion',false,'','Keine Original-Theoremkonklusion anwendbar');}
 el('energy-product').textContent=fmt(v.product);el('energy-derivative').textContent=fmt(v.derivative);el('energy-cancel-h').textContent=fmt(v.cancelH);el('energy-cancel-ap').textContent=fmt(v.cancelAP);el('energy-cancel-difference').textContent=fmt(v.cancelH-v.cancelAP);
 el('energy-lhs').textContent=fmt(v.lhs);el('energy-rhs').textContent=fmt(v.rhs);el('energy-residual').textContent=fmt(v.residual);el('energy-hprod-residual').textContent=fmt(v.hprodResidual);el('energy-hdap-residual').textContent=fmt(v.hdapResidual);
 var lines=['Eingaben: A='+fmt(v.a)+', P='+fmt(v.p)+', dAP='+fmt(v.dap)+', H='+fmt(v.h)+', E='+fmt(v.e)+', h′='+fmt(v.hp)+', φ′='+fmt(v.phi),'AP='+fmt(v.product)+' · AP−H='+fmt(v.hprodResidual),'Eh′+2φ′H='+fmt(v.derivative)+' · dAP−(Eh′+2φ′H)='+fmt(v.hdapResidual),'T_H=2φ′H='+fmt(v.cancelH)+' · T_AP=2APφ′='+fmt(v.cancelAP)+' · T_H−T_AP='+fmt(v.cancelH-v.cancelAP),'L=dAP−2APφ′='+fmt(v.lhs)+' · R=Eh′='+fmt(v.rhs)+' · L−R='+fmt(v.residual),'hprod='+hprod+' · hdAP='+hdap,'Theorem numerisch anwendbar='+applicable+' · Residuum numerisch null='+residualZero,'Vergleichstoleranz: 1e-12·max(1,|a|,|b|); nur Gleitkomma-Anzeige, kein Beweisersatz.'];
 if(!allFinite)lines.push('Warnung: mindestens ein Wert ist nicht endlich; keine numerische Theoremanwendung.');if(!applicable)lines.push('Kein Original-Gegenbeispiel: Bei verletzten Voraussetzungen ist das Theorem nicht anwendbar.');
 el('energy-calc').textContent=lines.join(String.fromCharCode(10));updatePlot(v);updateBars(v);renderStep(currentStep);
}
function renderStep(index){
 currentStep=Math.max(0,Math.min(2,index));var steps=document.querySelectorAll('.energy-step');steps.forEach(function(step,i){step.classList.toggle('active',i===currentStep);});
 el('energy-timeline').value=String(currentStep);el('energy-step-count').textContent='Schritt '+(currentStep+1)+'/3';
 document.querySelectorAll('[data-energy-step]').forEach(function(button){button.setAttribute('aria-pressed',Number(button.getAttribute('data-energy-step'))===currentStep?'true':'false');});
 var active=steps[currentStep];el('step-formula').textContent=active.getAttribute('data-formula');el('lab-step-note').textContent=stepNotes[currentStep];el('lab-panel').setAttribute('data-active-step',String(currentStep));
 el('energy-current-line').setAttribute('stroke-width',currentStep===0?'6':'2');el('energy-bar-h').setAttribute('opacity',currentStep===1?'1':'.55');el('energy-bar-ap').setAttribute('opacity',currentStep===1?'1':'.55');el('energy-zero-line').setAttribute('stroke-width',currentStep===2?'6':'2');var hasCurve=(el('energy-residual-line').getAttribute('d')||'').length>0;el('energy-current-point').setAttribute('r',!hasCurve?'0':currentStep===2?'11':'7');
}
function stop(){if(timer){clearInterval(timer);timer=null;}el('energy-play').textContent='Automatisch ▶';}
function go(index){stop();renderStep(index);}
function play(){if(timer){stop();return;}el('energy-play').textContent='Pause ⏸';timer=setInterval(function(){if(currentStep>=2){stop();return;}renderStep(currentStep+1);},Number(el('energy-speed').value));}
parameterIds.forEach(function(id){el(id).addEventListener('input',update);});
el('energy-phi-slider').addEventListener('input',function(){el('energy-phi').value=el('energy-phi-slider').value;update();});
document.querySelectorAll('[data-energy-preset]').forEach(function(button){button.addEventListener('click',function(){var values=presets[button.getAttribute('data-energy-preset')].v;parameterIds.forEach(function(id,i){el(id).value=String(values[i]);});update();});});
el('energy-prev').onclick=function(){go(currentStep-1);};el('energy-next').onclick=function(){go(currentStep+1);};el('energy-restart').onclick=function(){go(0);};el('energy-play').onclick=play;el('energy-pause').onclick=stop;
el('energy-timeline').oninput=function(){go(Number(el('energy-timeline').value));};document.querySelectorAll('[data-energy-step]').forEach(function(button){button.onclick=function(){go(Number(button.getAttribute('data-energy-step')));};});
el('energy-fullscreen').onclick=async function(){var root=el('proof-player');if(document.fullscreenElement){await document.exitFullscreen();}else if(root.requestFullscreen){await root.requestFullscreen();}};
el('proof-player').addEventListener('keydown',function(event){if(event.key==='ArrowRight'){event.preventDefault();go(currentStep+1);}if(event.key==='ArrowLeft'){event.preventDefault();go(currentStep-1);}if(event.key===' '){event.preventDefault();play();}if(event.key==='r'||event.key==='R'){go(0);}});
update();renderStep(0);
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
