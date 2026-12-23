#!/usr/bin/env python3
"""Build the individual bilingual RHPhaseParity.P_derivative research page.

The complex xi engine is embedded for reproducibility. The product-rule
laboratory, first central quotient, proof steps, formal evidence links and
scope are individual to P_derivative and use the shared native portal shell.
"""
from pathlib import Path
import hashlib
import html
import json
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
EV = ROOT / "data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_p_derivative.jsonl"
record = json.loads(next(line for line in PIN.read_text(encoding="utf-8").splitlines() if line.startswith("{")))
source_record = json.loads((EV / "source-record.json").read_text(encoding="utf-8"))
assert record["name"] == "RHPhaseParity.P_derivative"
assert source_record["declaration"] == record["name"]
assert source_record["sourceSha256"] == "504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6"
assert source_record["record"]["elaboratedType"] == record["elaboratedType"]
assert source_record["record"]["typeDepCount"] == 91 and source_record["record"]["proofDepCount"] == 177
elab = html.escape(record["elaboratedType"])
type_deps = "\n".join(f"<li><code>{html.escape(x)}</code></li>" for x in record["typeDeps"])
proof_deps = "\n".join(f"<li><code>{html.escape(x)}</code></li>" for x in record["proofDeps"])
source_record_hash = hashlib.sha256((EV / "source-record.json").read_bytes()).hexdigest()
reference_path = EV / "numerical-references.json"
references = json.loads(reference_path.read_text(encoding="utf-8"))
reference_script = ROOT / "scripts/reference_xi_phase_p_derivative.py"
assert references["mpmathDps"] == 60 and len(references["rows"]) == 5
assert references["fixedInputs"]["fitting"] is False
assert references["generatorSha256"] == hashlib.sha256(reference_script.read_bytes()).hexdigest()
reference_rows = "\n".join(
    f"<tr id=\"ref-row-{index}\"><td><code>{html.escape(row['x'])}</code></td><td><code>{html.escape(row['t'])}</code></td><td>{html.escape(row['displayP'])}</td><td>{html.escape(row['displayDerivative'])}</td><td>{html.escape(row['displayCentral'])}</td></tr>"
    for index, row in enumerate(references["rows"])
)
source_lines = (ROOT.parent / "beweise-repo/forschung/riemann/xi/XiPhase.lean").read_text(encoding="utf-8").splitlines()
lean = html.escape("\n".join(source_lines[73:82]))
assert source_lines[73] == "theorem P_derivative (x t : ℝ) :"
assert source_lines[81].endswith("reCLM.hasFDerivAt.comp_hasDerivAt x h")

prefix = r'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico">
<title>RHPhaseParity.P_derivative – Produktregel für den transversalen Zähler</title>
<link rel="stylesheet" href="../assets/css/site.css?v=20260805.16">
<link rel="stylesheet" href="../assets/css/proof-page.css?v=20261222.4">
<script defer src="../assets/js/site.js?v=20261222.3"></script>
<script defer src="../assets/js/mathjax-config.js?v=20260803.5"></script>
<script defer src="../assets/vendor/mathjax/tex-svg.js"></script>
<script defer src="../assets/js/proof-page.js?v=20261222.4"></script>
</head><body>
<a class="skip-link" href="#main">Skip to content</a>
<nav class="site-nav" aria-label="Main navigation"><div class="nav-inner">
<a class="brand" href="../index.html"><span class="brand-mark">Ξ</span><span><strong>Segmented Spacetime</strong><small>SSZ · RESEARCH PORTAL</small></span></a>
<button class="nav-button menu-toggle" aria-expanded="false" aria-label="Open navigation">Menu</button>
<div class="nav-links"><a href="../index.html">Overview</a><a href="../proofs.html" aria-current="page">Proofs</a><a href="../proof-atlas.html">Proof Atlas</a><a href="../euler-controller.html">Euler Controller</a><a href="../theory.html">Theory</a><a href="../evidence.html">Evidence</a><a href="../tests.html">Tests</a><a href="../reproducibility.html">Reproduce</a><button class="nav-button" data-theme-toggle aria-label="Toggle colour theme">◐ Theme</button></div>
</div></nav>
<main id="main" class="page proof-detail" data-no-generated-explanation data-portal-shell="20261222.4">
<nav class="breadcrumbs small" aria-label="Breadcrumb"><a href="../index.html">Overview</a><span>→</span><a href="../proofs.html">Proofs</a><span>→</span><a href="../proofs.html#domains">Riemann &amp; Zahlentheorie</a><span>→</span><a href="../proof-atlas.html">XiPhase.lean</a><span>→</span><span aria-current="page">RHPhaseParity.P_derivative</span></nav>
<header id="theorem-detail"><span class="badge">ÖFFENTLICHES THEOREM · KERNEL-EXPORT · COORDINATOR-REPRODUKTION · KEIN RH-BEWEIS</span>
<h1><code>RHPhaseParity.P_derivative</code></h1>
<p class="muted">Individuelle Theoremseite · beweise@<code>0bf3722</code> · XiPhase.lean:74–82<br>Quell-SHA-256: <code>504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6</code><br>Deklarations-ID: <code>p_derivative-031384e8ce</code> · Kernel-Name exakt und öffentlich</p>
<p><a href="https://github.com/error-wtf/beweise/blob/0bf3722a4e9bb07344f3b615fa00cf148182b36c/forschung/riemann/xi/XiPhase.lean#L74-L82">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/xi_phase_p_derivative.jsonl">Kernel-Export</a> · <a href="../data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722/evidence-summary.json">Evidence-Summary</a> · <a href="../data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722/source-record.json">Source-Record</a> · <a href="../data/proof-atlas/review/xi-phase-p-derivative.md">Unabhängiger Review</a></p></header>

'''

body = r'''<section class="panel" id="statement-panel"><h2>1. Frage, exakte Aussage und mathematische Idee</h2>
<p><strong>Welche Frage beantwortet der Satz?</strong> Für \(z=x+it\) und \(P(x,t)=\operatorname{Re}\!\left(X'(z)\overline{X(z)}\right)\) ableitet <code>P_derivative</code> die Funktion \(x\mapsto P(x,t)\). Die exakte Ableitung ist \(D(x,t)=\operatorname{Re}\!\left(X''(z)\overline{X(z)}\right)+\lVert X'(z)\rVert^2\).</p>
<p><strong>Warum relevant?</strong> <code>P</code> ist der transversale Zähler aus <code>XiTransverse.lean</code>; <code>normSq_horizontal</code> verwendet bereits \(2P\) als Ableitung der quadrierten Norm. <code>P_derivative</code> differenziert nun <code>P</code> selbst und liefert damit den nächsten Baustein für <code>laguerre_boundary</code>. Das ist keine Aussage über ein Vorzeichen von \(P\), keine Nullstellenlokalisierung und kein RH-Beweis.</p>
<div class="formula">\[\forall x,t\in\mathbb R:\qquad \operatorname{HasDerivAt}\nolimits\,(u\mapsto P(u,t))\;\Bigl(\operatorname{Re}(X''(x+it)\overline{X(x+it)})+\lVert X'(x+it)\rVert^2\Bigr)\;x.\]</div>
<details><summary>Exakter elaborierter Lean-Kernel-Typ</summary><pre>%%ELAB%%</pre></details>
<p><strong>Beweisidee:</strong> Schreibe \(P=\operatorname{Re}(F\cdot G)\) mit \(F(u)=X'(u+it)\) und \(G(u)=\overline{X(u+it)}\). Die Kettenregel liefert \(F'=X''\), <code>X_horizontal</code> und <code>.star</code> liefern \(G'=\overline{X'}\). Die Produktregel ergibt \(F'G+FG'\). Nach der stetigen Realprojektion wird \(\operatorname{Re}(X'\overline{X'})=\lVert X'\rVert^2\) mit <code>Complex.mul_conj</code> und <code>Complex.normSq_eq_norm_sq</code> identifiziert.</p></section>

<section id="visualization"><h2>2. Individuelles interaktives Produktregel-Labor</h2><div class="panel" id="lab-panel">
<p>Verändere <strong>x</strong>, <strong>t</strong> und <strong>h</strong>. Der Explorer berechnet \(P\) aus komplexen Richtungsdifferenzen und vergleicht zwei numerische Wege: den ersten zentralen Differenzenquotienten \((P(x+h)-P(x-h))/(2h)\) und die direkte Produktregel \(D=\operatorname{Re}(X''\overline X)+\lVert X'\rVert^2\). Zusätzlich werden die beiden Summanden und das Residuum ausgewiesen. Das ist eine numerische Gegenprobe, <strong>kein Beweis</strong>. ζ und Γ verwenden dieselbe Euler-transformierte η-Reihe (K=60) und Lanczos-/Reflexionsarithmetik wie die geprüften XiPhase-Seiten; alle \(P\)- und Produktregel-Größen sind individuell für diesen Satz konfiguriert.</p>
<div class="controls"><label>x <input id="x" type="range" min="-1" max="1" step="any" value="0.25"></label><label>t <input id="t" type="range" min="-25" max="25" step="any" value="0"></label><label>log₁₀(h) <input id="logh" type="range" min="-5" max="-1" step="0.1" value="-3"></label></div>
<div class="controls"><button type="button" data-x="0" data-t="0">(0,0)</button><button type="button" data-x="0.25" data-t="0">(1/4,0)</button><button type="button" data-x="-0.25" data-t="0">(−1/4,0)</button><button type="button" data-x="0" data-t="14.134725141734695">nullstellennah</button><button type="button" data-x="0.2" data-t="-5">(1/5,−5)</button></div>
<svg id="complex-plot" class="plot" viewBox="0 0 720 380" role="img" aria-label="Komplexer Punkt z sowie X, erste und zweite Richtungsableitung">
<rect x="20" y="20" width="680" height="340" fill="#080d18" stroke="#31405e"/>
<line x1="45" y1="190" x2="675" y2="190" stroke="#8ea4c7"/><line x1="360" y1="45" x2="360" y2="335" stroke="#8ea4c7"/>
<text x="50" y="180" class="label">Re</text><text x="370" y="55" class="label">Im</text><text id="z-label" x="50" y="355" class="label">z=½+x+it</text>
<circle id="z-point" cx="360" cy="190" r="7" fill="#78dce8"/>
<line id="x-arrow" x1="360" y1="190" x2="360" y2="140" stroke="#ffcc66" stroke-width="3"/><text id="x-label" x="370" y="140" class="label">X</text>
<line id="xp-arrow" x1="360" y1="190" x2="410" y2="190" stroke="#78dce8" stroke-width="3"/><text id="xp-label" x="415" y="180" class="label">X′</text>
<line id="xpp-arrow" x1="360" y1="190" x2="310" y2="190" stroke="#7ee2a8" stroke-width="3"/><text id="xpp-label" x="250" y="180" class="label">X″</text></svg>
<svg id="h-plot" class="plot" viewBox="0 0 720 280" role="img" aria-label="Zentraler Differenzenquotient und direkte Produktregel als Funktion von log h">
<rect x="35" y="20" width="650" height="220" fill="#080d18" stroke="#31405e"/><line x1="70" y1="210" x2="650" y2="210" stroke="#8ea4c7"/><line x1="70" y1="40" x2="70" y2="210" stroke="#8ea4c7"/>
<text x="655" y="215" class="label">log₁₀h</text><text id="h-y-label" x="40" y="35" class="label"></text><path id="central-curve" fill="none" stroke="#ffcc66" stroke-width="2"/><path id="direct-curve" fill="none" stroke="#78dce8" stroke-width="2" stroke-dasharray="5 3"/><line id="h-marker" x1="70" y1="40" x2="70" y2="210" stroke="#ff7b72" stroke-dasharray="3 3"/><circle id="h-point" cx="70" cy="100" r="6" fill="#7ee2a8"/></svg>
<pre id="calc" class="viz-output" aria-live="polite"></pre>
<div class="table-wrap"><table><thead><tr><th>h</th><th>zentraler Quotient</th><th>Produktregel D</th><th>Residuum</th><th>Auswahl</th></tr></thead><tbody id="h-rows"></tbody></table></div>
<p class="small muted">Der erste zentrale Quotient hat einen Diskretisierungsfehler der Größe \(O(h^2)\); kleine \(h\) können Rundung verstärken. Auch \(X'\) und \(X''\) werden im Labor selbst durch zentrale Differenzen mit demselben \(h\) approximiert; zentraler Quotient und direkte Produktregel teilen daher Diskretisierungsfehler, und das Residuum prüft die algebraische Produktregel-Identität numerisch, nicht die Ableitungswerte unabhängig. Die Vektoren in der komplexem Ebene sind nur für die Anzeige normiert, alle ausgegebenen Zahlen bleiben unnormiert. Aus numerischen Vorzeichen oder Näherungen wird kein zusätzlicher formaler Satz abgeleitet.</p></div></section>

<section id="proof-player" class="proof-player" tabindex="0"><h2>3. Individueller mathematischer Proof Player</h2><div class="panel">
<p class="small muted">Sechs autorierte Schritte mit Originalquelltext statt erfundener InfoTree-Zwischenziele. Der Player synchronisiert die Hervorhebung und geeignete Laborparameter; manuelle Werte werden nicht überschrieben.</p>
<div class="controls"><button id="prev" type="button">◀</button><button id="next" type="button">▶</button><button id="play" type="button">Automatisch ▶</button><button id="reset" type="button">↺</button><button id="fullscreen" type="button">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="5" value="0" aria-label="Beweisschritt auswählen">
<article class="step active" id="step-panel-0"><h3>1. \(P\) als Realteil eines Produkts</h3><p>Mit \(z=x+it\) ist \(P(x,t)=\operatorname{Re}(X'(z)\overline{X(z)})\). Zu differenzieren ist der Realteil des Produkts \(F(u)G(u)\) mit \(F(u)=X'(u+it)\) und \(G(u)=\overline{X(u+it)}\). Es ist keine Division durch \(X\) erforderlich; das Labor bleibt daher auch an Nullstellen definiert.</p><pre>def P (x t : ℝ) : ℝ := (deriv X (x + t*I) * conj (X (x + t*I))).re</pre></article>
<article class="step" id="step-panel-1"><h3>2. <code>hl</code>: reell-komplexe Einbettung</h3><p>Für \(u\mapsto u+it\) liefern <code>hasDerivAt_id'</code>, <code>.add_const (t*I)</code> und <code>.comp_ofReal</code> die Ableitung \(1\). Diese Einbettung wird für beide Faktoren verwendet.</p><pre>  have hl := ((hasDerivAt_id' (x:ℂ)).add_const (t*I)).comp_ofReal</pre></article>
<article class="step" id="step-panel-2"><h3>3. <code>hd</code>: Kettenregel für <code>deriv X</code></h3><p><code>X_entire.deriv (x+t*I)</code> liefert die Differenzierbarkeit von <code>deriv X</code>, nicht nur von \(X\). Nach Komposition mit <code>hl</code> und <code>rw [mul_one]</code> hat \(F\) die Ableitung \(X''(z)\).</p><pre>  have hd := (X_entire.deriv (x+t*I)).hasDerivAt.comp x hl
  rw [mul_one] at hd</pre></article>
<article class="step" id="step-panel-3"><h3>4. <code>X_horizontal</code>, <code>.star</code> und Produktregel</h3><p><code>X_horizontal x t</code> beweist die Ableitung \(X'(z)\) für \(u\mapsto X(u+it)\). <code>.star</code> überträgt dies auf den konjugierten Faktor. <code>hd.mul …</code> wendet die Produktregel an und erzeugt \(X''\overline X+X'\overline{X'}\).</p><pre>  have h := hd.mul (X_horizontal x t).star</pre></article>
<article class="step" id="step-panel-4"><h3>5. Realprojektion und Normquadrat</h3><p><code>reCLM.hasFDerivAt.comp_hasDerivAt</code> projiziert das Produkt reell. Die Simplifikation verwendet <code>Complex.mul_conj</code> und <code>Complex.normSq_eq_norm_sq</code>: \(\operatorname{Re}(X'\overline{X'})=\lVert X'\rVert^2\). So entsteht genau die Summe aus Produktterm und nichtnegativem Normterm.</p><pre>  simpa only [P, Function.comp_def, reCLM_apply, star_def, add_re, Complex.mul_conj,
    ofReal_re, Complex.normSq_eq_norm_sq] using! reCLM.hasFDerivAt.comp_hasDerivAt x h</pre></article>
<article class="step" id="step-panel-5"><h3>6. <code>deriv</code>-Gleichung und Konsumenten</h3><p>Aus <code>HasDerivAt</code> folgt die Gleichheit für <code>deriv (fun u =&gt; P u t) x</code>. Der frische Kernel-Export nennt <code>laguerre_boundary</code> als direkten Konsumenten und <code>laguerre_limit</code> nur indirekt. Keiner steht in den eigenen Zielabhängigkeiten; <code>A_derivative</code> und <code>A_second</code> werden hier nicht verwendet.</p><pre>(P_derivative x t).deriv</pre></article>
<p id="sync-note" class="small muted" aria-live="polite"></p></div></section>

<section><h2>4. Beispiele, Grenzfälle und Gegenproben</h2><div class="grid">
<div class="panel"><h3>Versionierte Coordinator-mpmath-Referenz (60 Dezimalstellen, gerundet)</h3><table><tr><th>x</th><th>t</th><th>P</th><th>D=Produktregel</th><th>zentraler Quotient</th></tr>%%REFERENCE_ROWS%%</table><p>Die Displaywerte stammen aus <a href="../data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722/numerical-references.json">numerical-references.json</a>, erzeugt durch <a href="../scripts/reference_xi_phase_p_derivative.py">reference_xi_phase_p_derivative.py</a> mit mpmath dps=60 und vor der Browser-Validierung festgelegten Paaren. Die Browser-QA rechnet unabhängig mit dps=50 nach. Alle Werte sind numerische Beispiele, keine exakten Spezialwert-Theoreme.</p></div>
<div class="panel"><h3>Grenzfälle und Gegenbeispiele</h3><ul><li><strong>x=0:</strong> <code>P_axis</code> gibt \(P(0,t)=0\); die Ableitung von \(P\) muss trotzdem nicht verschwinden. Die Referenz bei \((0,0)\) zeigt genau diesen Unterschied.</li><li><strong>Symmetrie:</strong> \(P(-x,t)=-P(x,t)\) und \(P(x,-t)=P(x,t)\) sind vorhandene Hilfssätze. Die Presets \((1/4,0)\) und \((-1/4,0)\) machen Vorzeichen und gleiche Ableitung numerisch sichtbar, ohne einen neuen Formalbeweis zu behaupten.</li><li><strong>Nullstelle:</strong> Bei exakt \(X(z)=0\) reduziert sich die formal bewiesene Formel zu \(\lVert X'(z)\rVert^2\). Die externe Ordinate \(14.134725141734695\) ist nur ein fester numerischer Eingang und wird nicht als exakte Nullstelle verifiziert.</li><li><strong>h-Grenzfälle:</strong> \(h=10^{-1}\) bis \(10^{-5}\) zeigt Diskretisierungsfehler und Rundung. Kein numerischer Grenzübergang ersetzt <code>HasDerivAt</code>.</li><li><strong>Gegenbeispiele:</strong> Es werden keine erfunden. Die isolierte <code>BrokenTarget</code>-Mutation ändert nur das Vorzeichen des Normterms und wird strikt abgelehnt. Das ist eine Negativkontrolle, kein Gegenbeispiel zum bewiesenen Theorem.</li></ul></div></div></section>

<section><h2>5. Formale Verifikation und tatsächliche Abhängigkeiten</h2><div class="panel"><table><tr><th>Prüfung</th><th>Ergebnis und Grenze</th></tr>
<tr><td>Frische Kompilierung</td><td>Zwei offizielle Läufe; XiCenter, XiTransverse und XiPhase jeweils frisch mit Lean 4.35.0-rc4 und <code>warningAsError=true</code>. Alle sieben Textartefakte sind byte-identisch.</td></tr>
<tr><td>Cache-Grenze</td><td>Die übrigen 20 Module der Import-Closure sind ein hash-gepinnter Abhängigkeitscache aus der Quittung <code>6c34e772…</code>, <strong>kein frisch durchgeführter Gesamt- oder Nanoda-Build</strong>.</td></tr>
<tr><td>Kernel und Axiome</td><td>trustLevel=0; 15 XiPhase-Konstanten exportiert und target-first sämtlich mit <code>#print axioms</code> geprüft. Ziel: genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; kein <code>sorryAx</code>.</td></tr>
<tr><td>Abhängigkeiten</td><td>91 typeDeps / 177 proofDeps. Required proofDeps umfassen <code>RHPhaseParity.X_horizontal</code>, <code>RHPhaseParity.X_entire</code>, <code>HasDerivAt.comp_ofReal</code>, <code>HasDerivAt.add_const</code>, <code>HasDerivAt.comp</code>, <code>HasDerivAt.mul</code>, <code>HasDerivAt.star</code>, <code>Complex.reCLM</code>, <code>Complex.mul_conj</code> und <code>Complex.normSq_eq_norm_sq</code>.</td></tr>
<tr><td>Antizirkularität</td><td>Verboten und frisch abwesend: Selbstreferenz <code>P_derivative</code>, <code>laguerre_boundary</code>, <code>laguerre_limit</code>, RH-Zielaussagen, <code>A_derivative</code>, <code>A_second</code> und <code>sorryAx</code>. Direkter Konsument ist <code>laguerre_boundary</code>; <code>laguerre_limit</code> ist nur indirekt.</td></tr>
<tr><td>Kontrollen</td><td>Zwei byte-identische Kontroll-Läufe: tatsächliche Reapplication, <code>.deriv</code>-Gleichung und unabhängige Produktregel ohne <code>P_derivative</code>; strikte Ablehnung von Vorzeichenmutation und <code>sorry</code>; injiziertes Axiom erkannt und von der Whitelist verworfen.</td></tr>
<tr><td>Review</td><td>Status, Befunde und Hashbindung des unabhängigen Read-only-Reviews stehen im <a href="../data/proof-atlas/review/xi-phase-p-derivative.md">Review-Dokument</a>. Coordinator-Reproduktion, unabhängiger Review und öffentliche Prüfung werden getrennt ausgewiesen; aus diesem Link allein folgt kein Verdict.</td></tr></table>
<details><summary>Alle 91 typeDeps (maschinell exportiert)</summary><ul>%%TYPE_DEPS%%</ul></details>
<details><summary>Alle 177 proofDeps (maschinell exportiert)</summary><ul>%%PROOF_DEPS%%</ul></details></div></section>

<section><h2>6. Originalquelltext, Historie und wissenschaftliche Grenzen</h2><div class="panel"><button id="copy-proof" type="button">Zielblock kopieren</button> <span id="copy-status" class="small"></span>
<pre id="lean-proof">%%LEAN%%</pre>
<p><strong>Historie:</strong> Genau ein ändernder Commit <code>c42650568430f071d653cdee1f5eee939e126c3e</code>; Einführung und HEAD sind byte-identisch. Es gibt keine korrigierte oder widerlegte Frühfassung dieses Zielblocks. <a href="../data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722/history-verification.json">History-Nachweis</a>. Zwei fehlgeschlagene Kontroll-Inputrevisionen und die korrigierte numerische Referenz sind in <a href="../data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722/process-incidents.md">process-incidents.md</a> preserved.</p>
<p><strong>Bewiesen:</strong> genau die genannte <code>HasDerivAt</code>-Aussage für alle reellen \(x,t\) unter den importierten Definitionen, <code>X_entire</code> und <code>X_horizontal</code>. <strong>Nicht bewiesen:</strong> RH, das offene Vorzeichentor <code>rh_of_P_region</code>, ein positives Laguerre-Vorzeichen, M1/T09, SSZ oder eine empirische physikalische Aussage. Numerische Übereinstimmung ist keine Verallgemeinerung und kein unabhängiger Naturgesetz-Nachweis.</p>
<p><strong>Weiterführend:</strong> <a href="xi-phase-a.html">A – individuelle Definitionsseite</a>; <a href="xi-phase-a-derivative.html">A_derivative</a>; <a href="xi-phase-a-second.html">A_second</a>; <a href="https://github.com/error-wtf/beweise/blob/0bf3722a4e9bb07344f3b615fa00cf148182b36c/forschung/riemann/xi/XiPhase.lean#L85-L97">laguerre_boundary/laguerre_limit – Originalquelle</a>. Für diese Konsumenten wird hier keine bereits vorhandene individuelle Kuration behauptet.</p></div></section>

<section lang="en" id="english"><h2>7. Complete English mathematical version</h2><div class="panel">
<h3>Statement and meaning</h3><p>For all real \(x,t\), put \(z=x+it\) and \(P(x,t)=\operatorname{Re}(X'(z)\overline{X(z)})\). The theorem states <code>HasDerivAt (fun u =&gt; P u t) ((deriv (deriv X) z * conj (X z)).re + ‖deriv X z‖^2) x</code>. In ordinary notation, \(\partial_xP=\operatorname{Re}(X''\overline X)+\lVert X'\rVert^2\). It is a product-rule result for the transverse numerator, not a proof of RH or of any sign hypothesis.</p>
<h3>Exact elaborated type</h3><pre>%%ELAB%%</pre>
<h3>Complete derivation</h3><ol><li><strong>Product form:</strong> Write \(P=\operatorname{Re}(FG)\) with \(F(u)=X'(u+it)\) and \(G(u)=\overline{X(u+it)}\). No division by \(X\) is needed, including at zeros.</li><li><strong>Embedding:</strong> <code>hasDerivAt_id'</code>, <code>.add_const (t*I)</code> and <code>.comp_ofReal</code> prove that \(u\mapsto u+it\) has derivative \(1\).</li><li><strong>Derivative of the first factor:</strong> <code>X_entire.deriv</code> supplies differentiability of <code>deriv X</code>. Composition with the embedding and <code>rw [mul_one]</code> gives \(F'=X''(z)\).</li><li><strong>Derivative of the second factor and product rule:</strong> <code>X_horizontal</code> gives the derivative of \(X(u+it)\), and <code>.star</code> transfers it to the conjugate. <code>hd.mul</code> yields \(X''\overline X+X'\overline{X'}\).</li><li><strong>Real projection:</strong> <code>reCLM</code> takes the real part. <code>Complex.mul_conj</code> and <code>Complex.normSq_eq_norm_sq</code> identify \(\operatorname{Re}(X'\overline{X'})\) with \(\lVert X'\rVert^2\), producing exactly the stated sum.</li><li><strong>Consequence and consumers:</strong> <code>.deriv</code> gives the equality for <code>deriv (fun u =&gt; P u t) x</code>. Fresh kernel dependencies identify <code>laguerre_boundary</code> as direct consumer and <code>laguerre_limit</code> as indirect. Neither occurs in the target's own dependencies; <code>A_derivative</code> and <code>A_second</code> are absent.</li></ol>
<h3>Interactive laboratory and edge cases</h3><p>The language-independent laboratory varies \(x,t,h\), recomputes \(P\), the first central quotient and both product-rule terms, and displays their residual. The laboratory itself approximates \(X'\) and \(X''\) by central differences with the same \(h\), so the central quotient and the direct product rule share discretization error; the residual numerically checks the algebraic product-rule identity, not the derivative values independently. At \(x=0\), <code>P_axis</code> gives \(P=0\) but not necessarily \(\partial_xP=0\). The \(x=\pm1/4\) presets illustrate the existing odd/even symmetries numerically. At an exact zero \(X=0\), the formal formula reduces to \(\lVert X'\rVert^2\); the external zero ordinate is not verified as an exact zero. Small \(h\) exposes roundoff, while large \(h\) exposes truncation. No counterexamples are invented; the sign-mutated BrokenTarget is only a rejected compiler control.</p>
<h3>Verification, provenance and limits</h3><p>Two official runs freshly compile XiCenter, XiTransverse and XiPhase with warnings as errors and all seven text artifacts are byte-identical. The other 20 modules are a hash-pinned dependency cache, not a fresh whole-repository or Nanoda rebuild. The trustLevel-0 export covers 15 constants; target-first axiom probes report only Classical.choice, Quot.sound and propext. There are 91 type dependencies and 177 proof dependencies. Two control runs verify actual reapplication, the deriv equality, an independent product rule without P_derivative, strict rejection of sorry and of the norm-term sign mutation, and rejection of an injected axiom. The source block is bound to commit <code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code>, lines 74–82, SHA-256 <code>504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6</code>. Its only changing commit is <code>c42650568430f071d653cdee1f5eee939e126c3e</code>, byte-identical to HEAD.</p>
<p><strong>Scope:</strong> Zero fitting and anti-circularity apply to the evidence, not to numerical parameter fitting. No RH, sign-gate, M1/T09, SSZ, physical or empirical closure is claimed. Numerical agreement is not a proof. The linked review document records the actual verdict, findings and hash binding; coordinator reproduction, independent read-only review and public verification are separate evidence levels, and the link alone implies no verdict.</p></div></section>
'''

footer = r'''</main>
<footer class="footer"><div class="footer-inner"><div><strong>Segmented Spacetime Research Portal</strong><p>Static, provenance-first documentation generated from the public SSZ research corpus. No trackers, database, backend, or browser token.</p></div><div><strong>Research</strong><p><a href="../theory.html">Theory</a><br><a href="../tests.html">Tests</a><br><a href="../repositories.html">Repositories</a></p></div><div><strong>Integrity</strong><p><a href="../reproducibility.html">Reproducibility</a><br><a href="../SCIENTIFIC_SCOPE.md">Scientific scope</a><br><a href="../CONFLICT_REPORT.md">Conflict report</a></p></div></div></footer>
'''

script = r'''  const xInput=document.getElementById('x'),tInput=document.getElementById('t'),hInput=document.getElementById('logh'),player=document.getElementById('proof-player');
  let manual=false,currentStep=0;const K=60;
  function c(re,im){return {re:re,im:im};}
  const C={add:(a,b)=>c(a.re+b.re,a.im+b.im),sub:(a,b)=>c(a.re-b.re,a.im-b.im),mul:(a,b)=>c(a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re),div:(a,b)=>{const d=b.re*b.re+b.im*b.im;return c((a.re*b.re+a.im*b.im)/d,(a.im*b.re-a.re*b.im)/d);},scale:(a,s)=>c(a.re*s,a.im*s),exp:a=>{const e=Math.exp(a.re);return c(e*Math.cos(a.im),e*Math.sin(a.im));},log:a=>c(Math.log(Math.hypot(a.re,a.im)),Math.atan2(a.im,a.re)),pow:(a,b)=>C.exp(C.mul(b,C.log(a)))};
  function csin(a){const d=C.sub(C.exp(c(-a.im,a.re)),C.exp(c(a.im,-a.re)));return c(d.im/2,-d.re/2);}
  const LANCZOS=[0.99999999999980993,676.5203681218851,-1259.1392167224028,771.32342877765313,-176.61502916214059,12.507343278686905,-0.13857109526572012,9.9843695780195716e-6,1.5056327351493116e-7];
  function cgamma(z){if(z.re<0.5){const s=csin(c(Math.PI*z.re,Math.PI*z.im)),g=cgamma(c(1-z.re,-z.im));return C.div(c(Math.PI,0),C.mul(s,g));}const zz=c(z.re-1,z.im);let x=c(LANCZOS[0],0);for(let i=1;i<9;i++)x=C.add(x,C.div(c(LANCZOS[i],0),c(zz.re+i,zz.im)));const t=c(zz.re+7.5,zz.im),tp=C.pow(t,c(zz.re+0.5,zz.im)),et=C.exp(c(-t.re,-t.im));return C.scale(C.mul(C.mul(tp,et),x),Math.sqrt(2*Math.PI));}
  function ceta(s){let row=[];for(let n=0;n<=K;n++)row.push(C.pow(c(n+1,0),c(-s.re,-s.im)));let eta=c(0,0),weight=0.5;for(let k=0;k<=K;k++){eta=C.add(eta,C.scale(row[0],weight));weight*=-0.5;const next=[];for(let n=0;n<row.length-1;n++)next.push(C.sub(row[n+1],row[n]));row=next;}return eta;}
  function czeta(s){const eta=ceta(s),twoPow=C.pow(c(2,0),c(1-s.re,-s.im));return C.div(eta,C.sub(c(1,0),twoPow));}
  function cxi(s){const half=C.scale(C.mul(s,C.sub(s,c(1,0))),0.5),piPow=C.exp(C.scale(c(-s.re/2,-s.im/2),Math.log(Math.PI))),g=cgamma(c(s.re/2,s.im/2)),z=czeta(s);return C.mul(C.mul(C.mul(half,piPow),g),z);}

  function zAt(x,t){return c(0.5+x,t);}
  function conj(a){return c(a.re,-a.im);}
  function fmt(v){if(!isFinite(v))return String(v);if(v!==0&&Math.abs(v)<1e-4||Math.abs(v)>=1e5)return v.toExponential(9);return v.toFixed(12);}
  function raw(x,t,h){
    const z=zAt(x,t),v=cxi(z),vp=cxi(c(z.re+h,z.im)),vm=cxi(c(z.re-h,z.im));
    const Xp=C.scale(C.sub(vp,vm),1/(2*h));
    const Xpp=C.scale(C.sub(C.add(vp,vm),C.scale(v,2)),1/(h*h));
    const P=C.mul(Xp,conj(v)).re,product=C.mul(Xpp,conj(v)).re,norm=Xp.re*Xp.re+Xp.im*Xp.im;
    return {x,t,h,X:v,Xp,Xpp,P,product,norm,direct:product+norm};
  }
  function evaluate(x,t,h){
    const e=raw(x,t,h),plus=raw(x+h,t,h),minus=raw(x-h,t,h),central=(plus.P-minus.P)/(2*h);
    return {...e,central,residual:central-e.direct};
  }
  function vector(id,label,w,cx,cy){
    const scale=60/Math.max(1e-12,Math.hypot(w.re,w.im)),x2=cx+w.re*scale,y2=cy-w.im*scale,el=document.getElementById(id);
    el.setAttribute('x2',x2.toFixed(2));el.setAttribute('y2',y2.toFixed(2));
    const text=document.getElementById(label);text.setAttribute('x',(x2+8).toFixed(2));text.setAttribute('y',(y2-8).toFixed(2));
  }
  function updateComplex(e){
    const zx=360+Math.max(-240,Math.min(240,e.x*120)),zy=190-Math.max(-120,Math.min(120,e.t*6));
    document.getElementById('z-point').setAttribute('cx',zx);document.getElementById('z-point').setAttribute('cy',zy);
    document.getElementById('z-label').textContent='z=½+x+it; x='+fmt(e.x)+', t='+fmt(e.t);
    for(const [id,label] of [['x-arrow','x-label'],['xp-arrow','xp-label'],['xpp-arrow','xpp-label']]){
      const el=document.getElementById(id);el.setAttribute('x1',zx);el.setAttribute('y1',zy);
    }
    vector('x-arrow','x-label',e.X,zx,zy);vector('xp-arrow','xp-label',e.Xp,zx,zy);vector('xpp-arrow','xpp-label',e.Xpp,zx,zy);
  }
  function updateHPlot(x,t,currentH,current){
    const samples=[];for(let i=0;i<=16;i++){const lh=-5+i*0.25,h=Math.pow(10,lh),e=evaluate(x,t,h);samples.push({lh,h,central:e.central,direct:e.direct});}
    const vals=samples.flatMap(e=>[e.central,e.direct]);let lo=Math.min(...vals),hi=Math.max(...vals),pad=(hi-lo)*0.1||Math.max(1e-8,Math.abs(hi)*0.1);lo-=pad;hi+=pad;
    const X=lh=>70+(lh+5)/4*580,Y=v=>210-(v-lo)/(hi-lo)*170;
    function path(key){return samples.map((e,i)=>(i?'L':'M')+X(e.lh).toFixed(2)+' '+Y(e[key]).toFixed(2)).join(' ');}
    document.getElementById('central-curve').setAttribute('d',path('central'));document.getElementById('direct-curve').setAttribute('d',path('direct'));
    const lh=Math.log10(currentH),markerX=X(lh);document.getElementById('h-marker').setAttribute('x1',markerX);document.getElementById('h-marker').setAttribute('x2',markerX);document.getElementById('h-point').setAttribute('cx',markerX);document.getElementById('h-point').setAttribute('cy',Y(current.central));document.getElementById('h-y-label').textContent='gelb: zentraler Quotient; cyan gestrichelt: Produktregel; Bereich '+fmt(lo)+' … '+fmt(hi);
  }
  function updateTable(x,t){
    const body=document.getElementById('h-rows');body.textContent='';[1e-1,1e-2,1e-3,1e-4,1e-5].forEach(h=>{const e=evaluate(x,t,h),tr=document.createElement('tr');[fmt(h),fmt(e.central),fmt(e.direct),fmt(e.residual)].forEach(v=>{const td=document.createElement('td');td.textContent=v;tr.appendChild(td);});const td=document.createElement('td'),button=document.createElement('button');button.type='button';button.textContent='h wählen';button.dataset.h=String(h);button.onclick=()=>{hInput.value=String(Math.log10(h));manual=true;update();};td.appendChild(button);tr.appendChild(td);body.appendChild(tr);});
  }
  const notes=['P als Realteil des Produkts F·G; keine Division durch X.','hl: die reell-komplexe Einbettung hat Tangente 1.','hd: X_entire.deriv und die Kettenregel für deriv X.','X_horizontal, star und hd.mul erzeugen die Produktregel.','reCLM, mul_conj und normSq_eq_norm_sq erzeugen den Normterm.','deriv-Gleichung und tatsächliche Konsumenten; kein RH-Schluss.'];
  function update(){
    const x=Number(xInput.value),t=Number(tInput.value),h=Math.pow(10,Number(hInput.value));
    if(!Number.isFinite(x)||!Number.isFinite(t)||!Number.isFinite(h)||h<=0){document.getElementById('calc').textContent='Ungültige Eingabe: x,t müssen endlich und h positiv endlich sein.';return;}
    const e=evaluate(x,t,h);updateComplex(e);updateHPlot(x,t,h,e);updateTable(x,t);
    document.getElementById('calc').textContent='x='+String(Number(x.toPrecision(12)))+'\nt='+String(Number(t.toPrecision(12)))+'\nh='+fmt(h)+'\nP(x,t)='+fmt(e.P)+'\nZentralerQuotient='+fmt(e.central)+'\nProduktregelD='+fmt(e.direct)+'\nProduktterm='+fmt(e.product)+'\nNormterm='+fmt(e.norm)+'\nResiduum='+fmt(e.residual)+'\nRe Xp='+fmt(e.Xp.re)+'\nIm Xp='+fmt(e.Xp.im)+'\nRe Xpp='+fmt(e.Xpp.re)+'\nIm Xpp='+fmt(e.Xpp.im);
    for(let i=0;i<6;i++)document.getElementById('step-panel-'+i).style.borderColor=i===currentStep?'#78dce8':'#31405e';document.getElementById('sync-note').textContent=notes[currentStep]+(manual?' Manuelle Parameter bleiben erhalten.':' Player-Preset aktiv.');
  }
  xInput.oninput=()=>{manual=true;update();};tInput.oninput=()=>{manual=true;update();};hInput.oninput=()=>{manual=true;update();};
  document.querySelectorAll('[data-x][data-t]').forEach(b=>b.onclick=()=>{xInput.value=b.dataset.x;tInput.value=b.dataset.t;manual=true;update();});
  player.addEventListener('proofstep',event=>{const detail=event.detail||{},requested=Number.isInteger(detail.index)?detail.index:0;currentStep=Math.max(0,Math.min(5,requested));if(!manual){const presets=[[0,0],[0.25,0],[0.25,0],[0.25,0],[0.25,0],[0,14.134725141734695]];xInput.value=String(presets[currentStep][0]);tInput.value=String(presets[currentStep][1]);hInput.value='-3';}update();});
  document.getElementById('copy-proof').onclick=async()=>{const status=document.getElementById('copy-status');try{await navigator.clipboard.writeText(document.getElementById('lean-proof').textContent);status.textContent='Kopiert.';}catch(e){status.textContent='Kopieren nicht verfügbar; bitte manuell auswählen.';}};
  update();
'''

page = prefix + body + footer + "<script>\n(function(){\n" + script + "\n})();\n</script></body></html>"

page = page.replace("%%ELAB%%", elab).replace("%%TYPE_DEPS%%", type_deps).replace("%%PROOF_DEPS%%", proof_deps).replace("%%REFERENCE_ROWS%%", reference_rows).replace("%%LEAN%%", lean)
out = ROOT / "proofs/xi-phase-p-derivative.html"
inline_scripts = re.findall(r"<script>(.*?)</script>", page, re.S)
assert inline_scripts, "inline laboratory script missing"
with tempfile.NamedTemporaryFile("w", suffix=".js", encoding="utf-8") as handle:
    handle.write(inline_scripts[-1])
    handle.flush()
    syntax = subprocess.run(["node", "--check", handle.name], text=True, capture_output=True, check=False)
assert syntax.returncode == 0, "inline JavaScript syntax failed: " + syntax.stderr
out.write_text(page, encoding="utf-8")
print("PAGE", out)
print("PAGE_SHA256", hashlib.sha256(out.read_bytes()).hexdigest())
print("SOURCE_RECORD_SHA256", source_record_hash)
print("BYTES", out.stat().st_size)
