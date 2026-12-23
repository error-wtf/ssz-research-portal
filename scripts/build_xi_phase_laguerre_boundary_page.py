#!/usr/bin/env python3
"""Build the individual bilingual RHPhaseParity.laguerre_boundary research page.

The complex xi engine is embedded for reproducibility. The axis-boundary
laboratory (A, A', A'' and the first central quotient of P at the symmetry
axis), proof steps, formal evidence links and scope are individual to
laguerre_boundary and use the shared native portal shell.
"""
from pathlib import Path
import hashlib
import html
import json
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
EV = ROOT / "data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_laguerre_boundary.jsonl"
record = json.loads(next(line for line in PIN.read_text(encoding="utf-8").splitlines() if line.startswith("{")))
source_record = json.loads((EV / "source-record.json").read_text(encoding="utf-8"))
assert record["name"] == "RHPhaseParity.laguerre_boundary"
assert source_record["declaration"] == record["name"]
assert source_record["sourceSha256"] == "504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6"
assert source_record["record"]["elaboratedType"] == record["elaboratedType"]
assert source_record["record"]["typeDepCount"] == 76 and source_record["record"]["proofDepCount"] == 219
elab = html.escape(record["elaboratedType"])
type_deps = "\n".join(f"<li><code>{html.escape(x)}</code></li>" for x in record["typeDeps"])
proof_deps = "\n".join(f"<li><code>{html.escape(x)}</code></li>" for x in record["proofDeps"])
source_record_hash = hashlib.sha256((EV / "source-record.json").read_bytes()).hexdigest()
reference_path = EV / "numerical-references.json"
references = json.loads(reference_path.read_text(encoding="utf-8"))
reference_script = ROOT / "scripts/reference_xi_phase_laguerre_boundary.py"
assert references["mpmathDps"] == 60 and len(references["rows"]) == 5
assert references["fixedInputs"]["fitting"] is False
assert references["generatorSha256"] == hashlib.sha256(reference_script.read_bytes()).hexdigest()
reference_rows = "\n".join(
    f"<tr id=\"ref-row-{index}\"><td><code>{html.escape(row['t'])}</code></td><td>{html.escape(row['displayA'])}</td><td>{html.escape(row['displayA1'])}</td><td>{html.escape(row['displayA2'])}</td><td>{html.escape(row['displayTarget'])}</td><td>{html.escape(row['displayCentral'])}</td></tr>"
    for index, row in enumerate(references["rows"])
)
source_lines = (ROOT.parent / "beweise-repo/forschung/riemann/xi/XiPhase.lean").read_text(encoding="utf-8").splitlines()
lean = html.escape("\n".join(source_lines[84:92]))
assert source_lines[84] == "theorem laguerre_boundary (t : ℝ) :"
assert source_lines[91].strip() == "ring"

prefix = r'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico">
<title>RHPhaseParity.laguerre_boundary – Exakter erster transversaler Term an der Symmetrieachse</title>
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
<nav class="breadcrumbs small" aria-label="Breadcrumb"><a href="../index.html">Overview</a><span>→</span><a href="../proofs.html">Proofs</a><span>→</span><a href="../proofs.html#domains">Riemann &amp; Zahlentheorie</a><span>→</span><a href="../proof-atlas.html">XiPhase.lean</a><span>→</span><span aria-current="page">RHPhaseParity.laguerre_boundary</span></nav>
<header id="theorem-detail"><span class="badge">ÖFFENTLICHES THEOREM · KERNEL-EXPORT · COORDINATOR-REPRODUKTION · KEIN RH-BEWEIS</span>
<h1><code>RHPhaseParity.laguerre_boundary</code></h1>
<p class="muted">Individuelle Theoremseite · beweise@<code>0bf3722</code> · XiPhase.lean:85–92<br>Quell-SHA-256: <code>504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6</code><br>Deklarations-ID: <code>laguerre_boundary-476ac6558f</code> · Kernel-Name exakt und öffentlich</p>
<p><a href="https://github.com/error-wtf/beweise/blob/0bf3722a4e9bb07344f3b615fa00cf148182b36c/forschung/riemann/xi/XiPhase.lean#L85-L92">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/xi_phase_laguerre_boundary.jsonl">Kernel-Export</a> · <a href="../data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722/evidence-summary.json">Evidence-Summary</a> · <a href="../data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722/source-record.json">Source-Record</a> · <a href="../data/proof-atlas/review/xi-phase-laguerre-boundary.md">Unabhängiger Review</a></p></header>

'''

body = r'''<section class="panel" id="statement-panel"><h2>1. Frage, exakte Aussage und mathematische Idee</h2>
<p><strong>Welche Frage beantwortet der Satz?</strong> An der Symmetrieachse \(x=0\) Ableitet <code>laguerre_boundary</code> die transversale Zählerfunktion \(x\mapsto P(x,t)\) exakt an der Stelle \(0\). Mit der Achsenfunktion \(A(t)=\operatorname{Re}X(it)\) lautet die Ableitung \(\partial_xP(0,t)=A'(t)^2-A(t)\,A''(t)\).</p>
<p><strong>Warum relevant?</strong> <code>P_derivative</code> liefert die Ableitung an jedem Punkt \(x\); dieser Satz spezialisiert sie auf die Achse und drückt sie allein durch die reelle Achsenfunktion \(A\) und ihre erste und zweite Ableitung aus. Genau dieser Ausdruck \(A'^2-A\,A''\) ist der Grenzterm, den der Konsument <code>laguerre_limit</code> für \(P(u,t)/u\) bei \(u\to0\) verwendet. Das ist eine Ableitungsidentität, <strong>keine</strong> Vorzeichenaussage über \(A'^2-A\,A''\), keine Nullstellenlokalisierung und kein RH-Beweis.</p>
<div class="formula">\[\forall t\in\mathbb R:\qquad \operatorname{HasDerivAt}\nolimits\,(u\mapsto P(u,t))\;\bigl(A'(t)^2-A(t)\,A''(t)\bigr)\;0.\]</div>
<details><summary>Exakter elaborierter Lean-Kernel-Typ</summary><pre>%%ELAB%%</pre></details>
<p><strong>Beweisidee:</strong> <code>P_derivative 0 t</code> gibt \(\partial_xP(0,t)=\operatorname{Re}(X''(it)\overline{X(it)})+\lVert X'(it)\rVert^2\). Auf der Achse ist \(X(it)\) reell (<code>A_real</code>), also \(\operatorname{Im}X(it)=0\) und \(\overline{X(it)}=A(t)\); außerdem ist \(\operatorname{Re}X'(it)=0\) (<code>X_deriv_axis</code>). Mit <code>A_derivative</code> (\(A'(t)=-\operatorname{Im}X'(it)\)) und <code>A_second</code> (\(A''(t)=-\operatorname{Re}X''(it)\)) wird der Ausdruck zu \((-A''(t))\,A(t)+(-A'(t))^2=A'(t)^2-A(t)A''(t)\); <code>ring</code> schließt die Algebra.</p></section>

<section id="visualization"><h2>2. Individuelles interaktives Achsen-Labor</h2><div class="panel" id="lab-panel">
<p>Verändere <strong>t</strong> und <strong>h</strong>. Der Explorer berechnet am Achsenpunkt \(z=it\) (also \(s=\tfrac12+it\) auf der kritischen Geraden) die Werte \(X\), \(X'\), \(X''\) numerisch und daraus \(A(t)=\operatorname{Re}X(it)\), \(A'(t)=-\operatorname{Im}X'(it)\), \(A''(t)=-\operatorname{Re}X''(it)\) sowie das Ziel \(T(t)=A'(t)^2-A(t)A''(t)\). Als unabhängiger numerischer Weg wird der erste zentrale Quotient \(C(h,t)=(P(h,t)-P(-h,t))/(2h)\) von \(P\) an der Achse berechnet und mit \(T(t)\) verglichen; zusätzlich dient die <code>P_derivative</code>-Form \(\operatorname{Re}(X''\overline X)+\lVert X'\rVert^2\) am Achsenpunkt als algebraische Gegenprobe. Das ist eine numerische Gegenprobe, <strong>kein Beweis</strong>. ζ und Γ verwenden dieselbe Euler-transformierte η-Reihe (K=60) und Lanczos-/Reflexionsarithmetik wie die geprüften XiPhase-Seiten.</p>
<div class="controls"><label>t <input id="t" type="range" min="-35" max="35" step="any" value="0"></label><label>log₁₀(h) <input id="logh" type="range" min="-5" max="-1" step="0.1" value="-3"></label></div>
<div class="controls"><button type="button" data-t="0">t=0</button><button type="button" data-t="1">t=1</button><button type="button" data-t="-2.5">t=−2,5</button><button type="button" data-t="14.134725141734695">nullstellennah</button><button type="button" data-t="30">t=30</button></div>
<svg id="complex-plot" class="plot" viewBox="0 0 720 380" role="img" aria-label="Kritische Gerade, Achsenpunkt s=1/2+it sowie X, erste und zweite Ableitung">
<rect x="20" y="20" width="680" height="340" fill="#080d18" stroke="#31405e"/>
<line x1="360" y1="45" x2="360" y2="335" stroke="#8ea4c7" stroke-dasharray="6 4"/><text x="370" y="55" class="label">kritische Gerade Re s=½</text>
<line x1="45" y1="190" x2="675" y2="190" stroke="#31405e"/><text x="50" y="180" class="label">Re</text><text x="370" y="325" class="label">Im</text>
<text id="z-label" x="50" y="355" class="label">s=½+it</text>
<circle id="z-point" cx="360" cy="190" r="7" fill="#78dce8"/>
<line id="x-arrow" x1="360" y1="190" x2="360" y2="140" stroke="#ffcc66" stroke-width="3"/><text id="x-label" x="370" y="140" class="label">X</text>
<line id="xp-arrow" x1="360" y1="190" x2="410" y2="190" stroke="#78dce8" stroke-width="3"/><text id="xp-label" x="415" y="180" class="label">X′</text>
<line id="xpp-arrow" x1="360" y1="190" x2="310" y2="190" stroke="#7ee2a8" stroke-width="3"/><text id="xpp-label" x="250" y="180" class="label">X″</text></svg>
<svg id="h-plot" class="plot" viewBox="0 0 720 280" role="img" aria-label="Zentraler Quotient von P an der Achse und Zielwert T(t) als Funktion von log h">
<rect x="35" y="20" width="650" height="220" fill="#080d18" stroke="#31405e"/><line x1="70" y1="210" x2="650" y2="210" stroke="#8ea4c7"/><line x1="70" y1="40" x2="70" y2="210" stroke="#8ea4c7"/>
<text x="655" y="215" class="label">log₁₀h</text><text id="h-y-label" x="40" y="35" class="label"></text><path id="central-curve" fill="none" stroke="#ffcc66" stroke-width="2"/><line id="target-line" x1="70" y1="100" x2="650" y2="100" stroke="#78dce8" stroke-width="2" stroke-dasharray="5 3"/><line id="h-marker" x1="70" y1="40" x2="70" y2="210" stroke="#ff7b72" stroke-dasharray="3 3"/><circle id="h-point" cx="70" cy="100" r="6" fill="#7ee2a8"/></svg>
<pre id="calc" class="viz-output" aria-live="polite"></pre>
<div class="table-wrap"><table><thead><tr><th>h</th><th>zentraler Quotient C(h,t)</th><th>Ziel T(t)</th><th>Residuum</th><th>Auswahl</th></tr></thead><tbody id="h-rows"></tbody></table></div>
<p class="small muted">Der erste zentrale Quotient hat einen Diskretisierungsfehler der Größe \(O(h^2)\); kleine \(h\) können Rundung verstärken. \(X'\) und \(X''\) werden im Labor selbst durch zentrale Differenzen mit demselben \(h\) approximiert; zentraler Quotient und Zielwert teilen daher Diskretisierungsfehler, und das Residuum prüft die algebraische Identität numerisch, nicht die Ableitungswerte unabhängig. Die formale Achsenrealität (\(\operatorname{Im}X(it)=0\), \(\operatorname{Re}X'(it)=0\)) gilt exakt nur im Satz; numerisch bleiben Restfehler sicht- und ausweisbar. Die Vektoren in der komplexen Ebene sind nur für die Anzeige normiert, alle ausgegebenen Zahlen bleiben unnormiert. Aus numerischen Vorzeichen oder Näherungen wird kein zusätzlicher formaler Satz abgeleitet.</p></div></section>

<section id="proof-player" class="proof-player" tabindex="0"><h2>3. Individueller mathematischer Proof Player</h2><div class="panel">
<p class="small muted">Sechs autorierte Schritte mit Originalquelltext statt erfundener InfoTree-Zwischenziele. Der Player synchronisiert die Hervorhebung und geeignete Laborparameter; manuelle Werte werden nicht überschrieben.</p>
<div class="controls"><button id="prev" type="button">◀</button><button id="next" type="button">▶</button><button id="play" type="button">Automatisch ▶</button><button id="reset" type="button">↺</button><button id="fullscreen" type="button">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="5" value="0" aria-label="Beweisschritt auswählen">
<article class="step active" id="step-panel-0"><h3>1. <code>him</code>: Die Achse ist reell</h3><p><code>A_real</code> besagt \(X(it)=(A(t):\mathbb C)\): der Funktionswert auf der imaginären Achse ist reell. Daher ist \(\operatorname{Im}X(it)=0\) — genau das lemma <code>him</code>, das am Ende die Imaginärterme eliminiert.</p><pre>  have him : (X (t*I)).im = 0 := by rw [← A_real, ofReal_im]</pre></article>
<article class="step" id="step-panel-1"><h3>2. <code>convert P_derivative 0 t using 1</code></h3><p><code>P_derivative</code> liefert die transversale Ableitung an jeder Stelle \(x\); bei \(x=0\) lautet sie \(\operatorname{Re}(X''(it)\overline{X(it)})+\lVert X'(it)\rVert^2\). <code>convert</code> reduziert das Ziel auf die Gleichheit dieses Ausdrucks mit dem Zielwert \(A'(t)^2-A(t)A''(t)\).</p><pre>  convert P_derivative 0 t using 1</pre></article>
<article class="step" id="step-panel-2"><h3>3. Achsenableitungen von \(A\)</h3><p><code>(A_derivative t).deriv</code> schreibt \(A'(t)=-\operatorname{Im}X'(it)\) um, <code>(A_second t).deriv</code> schreibt \(A''(t)=-\operatorname{Re}X''(it)\) um. Damit erscheint der Zielwert als \((- \operatorname{Im}X'(it))^2+A(t)\,\operatorname{Re}X''(it)\).</p><pre>  rw [(A_derivative t).deriv, (A_second t).deriv, ...</pre></article>
<article class="step" id="step-panel-3"><h3>4. Ausmultiplizieren auf der Achse</h3><p><code>ofReal_zero</code> und <code>zero_add</code> kollabieren \(0+t\cdot I\) zu \(t\cdot I\). <code>Complex.sq_norm</code> und <code>normSq_apply</code> zerlegen \(\lVert X'(it)\rVert^2\) in \(\operatorname{Re}^2+\operatorname{Im}^2\); <code>mul_re</code>, <code>conj_re</code>, <code>conj_im</code> zerlegen \(\operatorname{Re}(X''\overline X)\) in \(\operatorname{Re}X''\operatorname{Re}X+\operatorname{Im}X''\operatorname{Im}X\).</p><pre>  rw [..., ofReal_zero, zero_add, Complex.sq_norm,
    normSq_apply, mul_re, conj_re, conj_im, ...</pre></article>
<article class="step" id="step-panel-4"><h3>5. Achsensymmetrie und <code>ring</code></h3><p><code>X_deriv_axis</code> setzt \(\operatorname{Re}X'(it)=0\), <code>him</code> setzt \(\operatorname{Im}X(it)=0\), und <code>A</code> entfaltet \(A(t)=\operatorname{Re}X(it)\). Beide Seiten reduzieren sich auf \((\operatorname{Im}X'(it))^2+\operatorname{Re}X(it)\operatorname{Re}X''(it)\); <code>ring</code> schließt die polynomielle Identität.</p><pre>  rw [..., X_deriv_axis, him, A]
  ring</pre></article>
<article class="step" id="step-panel-5"><h3>6. Konsument und Antizirkularität</h3><p><code>laguerre_limit</code> verwendet <code>(laguerre_boundary t).tendsto_slope_zero</code> für den Grenzwert von \(P(u,t)/u\) bei \(u\to0\). Umgekehrt steht <code>laguerre_limit</code> nicht in den eigenen Abhängigkeiten des Ziels: Der frische Kernel-Export nennt als Vorgänger genau <code>P_derivative</code>, <code>A_derivative</code>, <code>A_second</code>, <code>A_real</code>, <code>X_deriv_axis</code> u. a. — keine Selbstreferenz, kein RH-Ziel, kein <code>sorryAx</code>.</p><pre>    (laguerre_boundary t).tendsto_slope_zero</pre></article>
<p id="sync-note" class="small muted" aria-live="polite"></p></div></section>

<section><h2>4. Beispiele, Grenzfälle und Gegenproben</h2><div class="grid">
<div class="panel"><h3>Versionierte Coordinator-mpmath-Referenz (60 Dezimalstellen, gerundet)</h3><table><tr><th>t</th><th>A(t)</th><th>A′(t)</th><th>A″(t)</th><th>T(t)=A′²−A·A″</th><th>zentraler Quotient</th></tr>%%REFERENCE_ROWS%%</table><p>Die Displaywerte stammen aus <a href="../data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722/numerical-references.json">numerical-references.json</a>, erzeugt durch <a href="../scripts/reference_xi_phase_laguerre_boundary.py">reference_xi_phase_laguerre_boundary.py</a> mit mpmath dps=60 und vor der Browser-Validierung festgelegten t-Werten und h=10⁻³. Die Browser-QA rechnet unabhängig mit dps=50 nach. Alle Werte sind numerische Beispiele, keine exakten Spezialwert-Theoreme.</p></div>
<div class="panel"><h3>Grenzfälle und Gegenbeispiele</h3><ul><li><strong>t=0:</strong> \(A\) ist gerade in \(t\), also \(A'(0)=0\); der Zielwert reduziert sich numerisch zu \(-A(0)A''(0)\). Die Referenz zeigt genau diesen Fall.</li><li><strong>Nullstellennähe:</strong> Bei \(t=14.134725141734695\) ist \(X(it)=\xi(\tfrac12+it)\) numerisch nahe \(0\); dann dominiert \(A'(t)^2\) den Zielwert. Die Ordinate ist nur ein fester numerischer Eingang und wird nicht als exakte Nullstelle verifiziert.</li><li><strong>Großes \(|t|\):</strong> Bei \(t=30\) sind \(A\), \(A'\), \(A''\) und \(T\) betragsmäßig klein; die Anzeige verwendet Exponentialdarstellung, und Rundung wird bei kleinen \(h\) sichtbar.</li><li><strong>h-Grenzfälle:</strong> \(h=10^{-1}\) bis \(10^{-5}\) zeigt Diskretisierungsfehler und Rundung. Kein numerischer Grenzübergang ersetzt <code>HasDerivAt</code>.</li><li><strong>Gegenbeispiele:</strong> Es werden keine erfunden. Die isolierte <code>BrokenTarget</code>-Mutation ändert nur das Vorzeichen vor dem Term \(A\cdot A''\) und wird strikt abgelehnt. Das ist eine Negativkontrolle, kein Gegenbeispiel zum bewiesenen Theorem.</li></ul></div></div></section>

<section><h2>5. Formale Verifikation und tatsächliche Abhängigkeiten</h2><div class="panel"><table><tr><th>Prüfung</th><th>Ergebnis und Grenze</th></tr>
<tr><td>Frische Kompilierung</td><td>Zwei offizielle Läufe; XiCenter, XiTransverse und XiPhase jeweils frisch mit Lean 4.35.0-rc4 und <code>warningAsError=true</code>. Alle sieben Textartefakte sind byte-identisch.</td></tr>
<tr><td>Cache-Grenze</td><td>Die übrigen 20 Module der Import-Closure sind ein hash-gepinnter Abhängigkeitscache aus der Quittung <code>6c34e772…</code>, <strong>kein frisch durchgeführter Gesamt- oder Nanoda-Build</strong>.</td></tr>
<tr><td>Kernel und Axiome</td><td>trustLevel=0; 15 XiPhase-Konstanten exportiert und target-first sämtlich mit <code>#print axioms</code> geprüft. Ziel: genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; kein <code>sorryAx</code>.</td></tr>
<tr><td>Abhängigkeiten</td><td>76 typeDeps / 219 proofDeps. Required proofDeps umfassen <code>RHPhaseParity.P_derivative</code>, <code>RHPhaseParity.A_derivative</code>, <code>RHPhaseParity.A_second</code>, <code>RHPhaseParity.A_real</code>, <code>RHPhaseParity.X_deriv_axis</code>, <code>Complex.sq_norm</code>, <code>Complex.normSq_apply</code>, <code>Complex.mul_re</code>, <code>Complex.conj_re</code>, <code>Complex.conj_im</code>, <code>Complex.ofReal_zero</code>, <code>Complex.ofReal_im</code> und <code>zero_add</code>.</td></tr>
<tr><td>Antizirkularität</td><td>Verboten und frisch abwesend: Selbstreferenz <code>laguerre_boundary</code>, der Konsument <code>laguerre_limit</code>, RH-Zielaussagen und <code>sorryAx</code>. Einziger direkter Kernel-Konsument ist <code>laguerre_limit</code>; dieser hat im Export selbst keine Konsumenten.</td></tr>
<tr><td>Kontrollen</td><td>Zwei byte-identische Kontroll-Läufe: tatsächliche Reapplication, <code>.deriv</code>-Gleichung und eine unabhängige Herleitung mit inline produktregel ohne <code>laguerre_boundary</code>, <code>laguerre_limit</code> und <code>P_derivative</code>; strikte Ablehnung von Vorzeichenmutation und <code>sorry</code>; injiziertes Axiom erkannt und von der Whitelist verworfen.</td></tr>
<tr><td>Review</td><td>Status, Befunde und Hashbindung des unabhängigen Read-only-Reviews stehen im <a href="../data/proof-atlas/review/xi-phase-laguerre-boundary.md">Review-Dokument</a>. Coordinator-Reproduktion, unabhängiger Review und öffentliche Prüfung werden getrennt ausgewiesen; aus diesem Link allein folgt kein Verdict.</td></tr></table>
<details><summary>Alle 76 typeDeps (maschinell exportiert)</summary><ul>%%TYPE_DEPS%%</ul></details>
<details><summary>Alle 219 proofDeps (maschinell exportiert)</summary><ul>%%PROOF_DEPS%%</ul></details></div></section>

<section><h2>6. Originalquelltext, Historie und wissenschaftliche Grenzen</h2><div class="panel"><button id="copy-proof" type="button">Zielblock kopieren</button> <span id="copy-status" class="small"></span>
<pre id="lean-proof">%%LEAN%%</pre>
<p><strong>Historie:</strong> Genau ein ändernder Commit <code>c42650568430f071d653cdee1f5eee939e126c3e</code>; Einführung und HEAD sind byte-identisch. Es gibt keine korrigierte oder widerlegte Frühfassung dieses Zielblocks. <a href="../data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722/history-verification.json">History-Nachweis</a>. Fehlgeschlagene Preliminary-Iterationen und der Discovery-Pretest sind in <a href="../data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722/process-incidents.md">process-incidents.md</a> preserved.</p>
<p><strong>Bewiesen:</strong> genau die genannte <code>HasDerivAt</code>-Aussage für alle reellen \(t\) unter den importierten Definitionen, <code>A_real</code>, <code>X_deriv_axis</code>, <code>A_derivative</code>, <code>A_second</code> und <code>P_derivative</code>. <strong>Nicht bewiesen:</strong> RH, das offene Vorzeichentor <code>rh_of_P_region</code>, ein Vorzeichen von \(A'^2-A\,A''\) (etwa eine Laguerre-Ungleichung für \(\xi\)), M1/T09, SSZ oder eine empirische physikalische Aussage. Numerische Übereinstimmung ist keine Verallgemeinerung und kein unabhängiger Naturgesetz-Nachweis.</p>
<p><strong>Weiterführend:</strong> <a href="xi-phase-p-derivative.html">P_derivative – individuelle Seite</a>; <a href="xi-phase-a-derivative.html">A_derivative</a>; <a href="xi-phase-a-second.html">A_second</a>; <a href="xi-phase-a.html">A – individuelle Definitionsseite</a>; <a href="https://github.com/error-wtf/beweise/blob/0bf3722a4e9bb07344f3b615fa00cf148182b36c/forschung/riemann/xi/XiPhase.lean#L94-L99">laguerre_limit – Originalquelle</a>. Für den Konsumenten wird hier keine bereits vorhandene individuelle Kuration behauptet.</p></div></section>

<section lang="en" id="english"><h2>7. Complete English mathematical version</h2><div class="panel">
<h3>Statement and meaning</h3><p>For all real \(t\), with \(A(t)=\operatorname{Re}X(it)\) and \(P(x,t)=\operatorname{Re}(X'(x+it)\overline{X(x+it)})\), the theorem states <code>HasDerivAt (fun u =&gt; P u t) (deriv A t ^ 2 - A t * deriv (deriv A) t) 0</code>. In ordinary notation, \(\partial_xP(0,t)=A'(t)^2-A(t)\,A''(t)\): the exact first transverse term of \(P\) at the symmetry axis, expressed solely through the real axis function \(A\) and its first two derivatives. It is a derivative identity, not a sign statement about \(A'^2-A\,A''\), not a zero localization and not a proof of RH.</p>
<h3>Exact elaborated type</h3><pre>%%ELAB%%</pre>
<h3>Complete derivation</h3><ol><li><strong>Axis realness:</strong> <code>A_real</code> gives \(X(it)=(A(t):\mathbb C)\), hence \(\operatorname{Im}X(it)=0\) (lemma <code>him</code>).</li><li><strong>Reduction to the transverse derivative:</strong> <code>convert P_derivative 0 t using 1</code> reduces the goal to \(\operatorname{Re}(X''(it)\overline{X(it)})+\lVert X'(it)\rVert^2=A'(t)^2-A(t)A''(t)\).</li><li><strong>Axis derivatives of \(A\):</strong> <code>(A_derivative t).deriv</code> rewrites \(A'(t)=-\operatorname{Im}X'(it)\); <code>(A_second t).deriv</code> rewrites \(A''(t)=-\operatorname{Re}X''(it)\).</li><li><strong>Expansion on the axis:</strong> <code>ofReal_zero</code>, <code>zero_add</code> collapse \(0+tI\) to \(tI\); <code>Complex.sq_norm</code>, <code>normSq_apply</code> split \(\lVert X'\rVert^2\) into \(\operatorname{Re}^2+\operatorname{Im}^2\); <code>mul_re</code>, <code>conj_re</code>, <code>conj_im</code> split \(\operatorname{Re}(X''\overline X)\) into \(\operatorname{Re}X''\operatorname{Re}X+\operatorname{Im}X''\operatorname{Im}X\).</li><li><strong>Axis symmetry and ring:</strong> <code>X_deriv_axis</code> sets \(\operatorname{Re}X'(it)=0\), <code>him</code> sets \(\operatorname{Im}X(it)=0\), and <code>A</code> unfolds \(A(t)=\operatorname{Re}X(it)\). Both sides reduce to \((\operatorname{Im}X'(it))^2+\operatorname{Re}X(it)\operatorname{Re}X''(it)\), and <code>ring</code> closes the polynomial identity.</li><li><strong>Consumer and anti-circularity:</strong> <code>laguerre_limit</code> applies <code>(laguerre_boundary t).tendsto_slope_zero</code> to \(P(u,t)/u\) as \(u\to0\). The fresh kernel export lists <code>P_derivative</code>, <code>A_derivative</code>, <code>A_second</code>, <code>A_real</code>, <code>X_deriv_axis</code> among the target's own dependencies — no self-reference, no <code>laguerre_limit</code>, no RH target, no <code>sorryAx</code>.</li></ol>
<h3>Interactive laboratory and edge cases</h3><p>The language-independent laboratory varies \(t\) and \(h\), recomputes \(X,X',X''\) at the axis point \(s=\tfrac12+it\) on the critical line, derives \(A,A',A''\) and the target \(T=A'^2-A\,A''\), and compares the first central quotient \((P(h,t)-P(-h,t))/(2h)\) against \(T\); the <code>P_derivative</code> form \(\operatorname{Re}(X''\overline X)+\lVert X'\rVert^2\) at the axis serves as an algebraic cross-check. The laboratory itself approximates \(X'\) and \(X''\) by central differences with the same \(h\), so the central quotient and the target share discretization error; the residual numerically checks the algebraic identity, not the derivative values independently. At \(t=0\), evenness of \(A\) gives \(A'(0)=0\) numerically. Near \(t=14.134725141734695\), \(X(it)\) is numerically close to zero and \(A'^2\) dominates; the ordinate is a fixed numerical input, not a verified exact zero. Small \(h\) exposes roundoff, large \(h\) truncation. No counterexamples are invented; the sign-mutated BrokenTarget is only a rejected compiler control.</p>
<h3>Verification, provenance and limits</h3><p>Two official runs freshly compile XiCenter, XiTransverse and XiPhase with warnings as errors and all seven text artifacts are byte-identical. The other 20 modules are a hash-pinned dependency cache, not a fresh whole-repository or Nanoda rebuild. The trustLevel-0 export covers 15 constants; target-first axiom probes report only Classical.choice, Quot.sound and propext. There are 76 type dependencies and 219 proof dependencies. Two control runs verify actual reapplication, the deriv equality, an independent derivation with an inlined product rule referencing neither laguerre_boundary, laguerre_limit nor P_derivative, strict rejection of sorry and of the sign mutation before the \(A\cdot A''\) term, and rejection of an injected axiom. The source block is bound to commit <code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code>, lines 85–92, SHA-256 <code>504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6</code>. Its only changing commit is <code>c42650568430f071d653cdee1f5eee939e126c3e</code>, byte-identical to HEAD.</p>
<p><strong>Scope:</strong> Zero fitting and anti-circularity apply to the evidence, not to numerical parameter fitting. No RH, sign-gate, Laguerre-inequality, M1/T09, SSZ, physical or empirical closure is claimed. Numerical agreement is not a proof. The linked review document records the actual verdict, findings and hash binding; coordinator reproduction, independent read-only review and public verification are separate evidence levels, and the link alone implies no verdict.</p></div></section>
'''

footer = r'''</main>
<footer class="footer"><div class="footer-inner"><div><strong>Segmented Spacetime Research Portal</strong><p>Static, provenance-first documentation generated from the public SSZ research corpus. No trackers, database, backend, or browser token.</p></div><div><strong>Research</strong><p><a href="../theory.html">Theory</a><br><a href="../tests.html">Tests</a><br><a href="../repositories.html">Repositories</a></p></div><div><strong>Integrity</strong><p><a href="../reproducibility.html">Reproducibility</a><br><a href="../SCIENTIFIC_SCOPE.md">Scientific scope</a><br><a href="../CONFLICT_REPORT.md">Conflict report</a></p></div></div></footer>
'''

script = r'''  const tInput=document.getElementById('t'),hInput=document.getElementById('logh'),player=document.getElementById('proof-player');
  let manual=false,currentStep=0;const K=60;
  function c(re,im){return {re:re,im:im};}
  const C={add:(a,b)=>c(a.re+b.re,a.im+b.im),sub:(a,b)=>c(a.re-b.re,a.im-b.im),mul:(a,b)=>c(a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re),div:(a,b)=>{const d=b.re*b.re+b.im*b.im;return c((a.re*b.re+a.im*b.im)/d,(a.im*b.re-a.re*b.im)/d);},scale:(a,s)=>c(a.re*s,a.im*s),exp:a=>{const e=Math.exp(a.re);return c(e*Math.cos(a.im),e*Math.sin(a.im));},log:a=>c(Math.log(Math.hypot(a.re,a.im)),Math.atan2(a.im,a.re)),pow:(a,b)=>C.exp(C.mul(b,C.log(a)))};
  function csin(a){const d=C.sub(C.exp(c(-a.im,a.re)),C.exp(c(a.im,-a.re)));return c(d.im/2,-d.re/2);}
  const LANCZOS=[0.99999999999980993,676.5203681218851,-1259.1392167224028,771.32342877765313,-176.61502916214059,12.507343278686905,-0.13857109526572012,9.9843695780195716e-6,1.5056327351493116e-7];
  function cgamma(z){if(z.re<0.5){const s=csin(c(Math.PI*z.re,Math.PI*z.im)),g=cgamma(c(1-z.re,-z.im));return C.div(c(Math.PI,0),C.mul(s,g));}const zz=c(z.re-1,z.im);let x=c(LANCZOS[0],0);for(let i=1;i<9;i++)x=C.add(x,C.div(c(LANCZOS[i],0),c(zz.re+i,zz.im)));const t=c(zz.re+7.5,zz.im),tp=C.pow(t,c(zz.re+0.5,zz.im)),et=C.exp(c(-t.re,-t.im));return C.scale(C.mul(C.mul(tp,et),x),Math.sqrt(2*Math.PI));}
  function ceta(s){let row=[];for(let n=0;n<=K;n++)row.push(C.pow(c(n+1,0),c(-s.re,-s.im)));let eta=c(0,0),weight=0.5;for(let k=0;k<=K;k++){eta=C.add(eta,C.scale(row[0],weight));weight*=-0.5;const next=[];for(let n=0;n<row.length-1;n++)next.push(C.sub(row[n+1],row[n]));row=next;}return eta;}
  function czeta(s){const eta=ceta(s),twoPow=C.pow(c(2,0),c(1-s.re,-s.im));return C.div(eta,C.sub(c(1,0),twoPow));}
  function cxi(s){const half=C.scale(C.mul(s,C.sub(s,c(1,0))),0.5),piPow=C.exp(C.scale(c(-s.re/2,-s.im/2),Math.log(Math.PI))),g=cgamma(c(s.re/2,s.im/2)),z=czeta(s);return C.mul(C.mul(C.mul(half,piPow),g),z);}

  function sAt(x,t){return c(0.5+x,t);}
  function conj(a){return c(a.re,-a.im);}
  function fmt(v){if(!isFinite(v))return String(v);if(v!==0&&Math.abs(v)<1e-4||Math.abs(v)>=1e5)return v.toExponential(9);return v.toFixed(12);}
  function raw(x,t,h){
    const s=sAt(x,t),v=cxi(s),vp=cxi(c(s.re+h,s.im)),vm=cxi(c(s.re-h,s.im));
    const Xp=C.scale(C.sub(vp,vm),1/(2*h));
    const Xpp=C.scale(C.sub(C.add(vp,vm),C.scale(v,2)),1/(h*h));
    const P=C.mul(Xp,conj(v)).re;
    return {x,t,h,X:v,Xp,Xpp,P};
  }
  function axis(t,h){
    const e=raw(0,t,h),A=e.X.re,A1=-e.Xp.im,A2=-e.Xpp.re;
    const target=A1*A1-A*A2;
    const pform=C.mul(e.Xpp,conj(e.X)).re+(e.Xp.re*e.Xp.re+e.Xp.im*e.Xp.im);
    return {...e,A,A1,A2,target,pform,pformResidual:pform-target,axisIm:e.X.im,axisReXp:e.Xp.re};
  }
  function evaluate(t,h){
    const a=axis(t,h),plus=raw(h,t,h),minus=raw(-h,t,h),central=(plus.P-minus.P)/(2*h);
    return {...a,central,residual:central-a.target};
  }
  function vector(id,label,w,cx,cy){
    const scale=60/Math.max(1e-12,Math.hypot(w.re,w.im)),x2=cx+w.re*scale,y2=cy-w.im*scale,el=document.getElementById(id);
    el.setAttribute('x2',x2.toFixed(2));el.setAttribute('y2',y2.toFixed(2));
    const text=document.getElementById(label);text.setAttribute('x',(x2+8).toFixed(2));text.setAttribute('y',(y2-8).toFixed(2));
  }
  function updateComplex(e){
    const zx=360,zy=190-Math.max(-120,Math.min(120,e.t*6));
    document.getElementById('z-point').setAttribute('cx',zx);document.getElementById('z-point').setAttribute('cy',zy);
    document.getElementById('z-label').textContent='s=½+it; t='+fmt(e.t);
    for(const [id,label] of [['x-arrow','x-label'],['xp-arrow','xp-label'],['xpp-arrow','xpp-label']]){
      const el=document.getElementById(id);el.setAttribute('x1',zx);el.setAttribute('y1',zy);
    }
    vector('x-arrow','x-label',e.X,zx,zy);vector('xp-arrow','xp-label',e.Xp,zx,zy);vector('xpp-arrow','xpp-label',e.Xpp,zx,zy);
  }
  function updateHPlot(t,currentH,current){
    const samples=[];for(let i=0;i<=16;i++){const lh=-5+i*0.25,h=Math.pow(10,lh),e=evaluate(t,h);samples.push({lh,h,central:e.central});}
    const vals=samples.map(e=>e.central).concat([current.target]);let lo=Math.min(...vals),hi=Math.max(...vals),pad=(hi-lo)*0.1||Math.max(1e-8,Math.abs(hi)*0.1);lo-=pad;hi+=pad;
    const X=lh=>70+(lh+5)/4*580,Y=v=>210-(v-lo)/(hi-lo)*170;
    document.getElementById('central-curve').setAttribute('d',samples.map((e,i)=>(i?'L':'M')+X(e.lh).toFixed(2)+' '+Y(e.central).toFixed(2)).join(' '));
    const ty=Y(current.target);document.getElementById('target-line').setAttribute('y1',ty.toFixed(2));document.getElementById('target-line').setAttribute('y2',ty.toFixed(2));
    const lh=Math.log10(currentH),markerX=X(lh);document.getElementById('h-marker').setAttribute('x1',markerX);document.getElementById('h-marker').setAttribute('x2',markerX);document.getElementById('h-point').setAttribute('cx',markerX);document.getElementById('h-point').setAttribute('cy',Y(current.central));document.getElementById('h-y-label').textContent='gelb: zentraler Quotient; cyan gestrichelt: Ziel T(t); Bereich '+fmt(lo)+' … '+fmt(hi);
  }
  function updateTable(t){
    const body=document.getElementById('h-rows');body.textContent='';[1e-1,1e-2,1e-3,1e-4,1e-5].forEach(h=>{const e=evaluate(t,h),tr=document.createElement('tr');[fmt(h),fmt(e.central),fmt(e.target),fmt(e.residual)].forEach(v=>{const td=document.createElement('td');td.textContent=v;tr.appendChild(td);});const td=document.createElement('td'),button=document.createElement('button');button.type='button';button.textContent='h wählen';button.dataset.h=String(h);button.onclick=()=>{hInput.value=String(Math.log10(h));manual=true;update();};td.appendChild(button);tr.appendChild(td);body.appendChild(tr);});
  }
  const notes=['him: X(it) ist reell (A_real), also Im X(it)=0.','convert P_derivative 0 t: transversale Ableitung an der Achse.','A_derivative/A_second: A′(t)=−Im X′(it), A″(t)=−Re X″(it).','sq_norm, normSq_apply, mul_re, conj_re, conj_im: Ausmultiplizieren.','X_deriv_axis, him, A und ring: beide Seiten identisch.','Konsument laguerre_limit; keine Selbstreferenz, kein RH-Schluss.'];
  function update(){
    const t=Number(tInput.value),h=Math.pow(10,Number(hInput.value));
    if(!Number.isFinite(t)||!Number.isFinite(h)||h<=0){document.getElementById('calc').textContent='Ungültige Eingabe: t muss endlich und h positiv endlich sein.';return;}
    const e=evaluate(t,h);updateComplex(e);updateHPlot(t,h,e);updateTable(t);
    document.getElementById('calc').textContent='t='+String(Number(t.toPrecision(12)))+'\nh='+fmt(h)+'\nA(t)='+fmt(e.A)+'\nA1(t)='+fmt(e.A1)+'\nA2(t)='+fmt(e.A2)+'\nA1^2='+fmt(e.A1*e.A1)+'\n-A*A2='+fmt(-e.A*e.A2)+'\nTarget='+fmt(e.target)+'\nZentralerQuotient='+fmt(e.central)+'\nResiduum='+fmt(e.residual)+'\nPDerivativeForm='+fmt(e.pform)+'\nPFormResiduum='+fmt(e.pformResidual)+'\nImXAxis='+fmt(e.axisIm)+'\nReXpAxis='+fmt(e.axisReXp);
    for(let i=0;i<6;i++)document.getElementById('step-panel-'+i).style.borderColor=i===currentStep?'#78dce8':'#31405e';document.getElementById('sync-note').textContent=notes[currentStep]+(manual?' Manuelle Parameter bleiben erhalten.':' Player-Preset aktiv.');
  }
  tInput.oninput=()=>{manual=true;update();};hInput.oninput=()=>{manual=true;update();};
  document.querySelectorAll('[data-t]').forEach(b=>b.onclick=()=>{tInput.value=b.dataset.t;manual=true;update();});
  player.addEventListener('proofstep',event=>{const detail=event.detail||{},requested=Number.isInteger(detail.index)?detail.index:0;currentStep=Math.max(0,Math.min(5,requested));if(!manual){const presets=[0,0,1,1,14.134725141734695,0];tInput.value=String(presets[currentStep]);hInput.value='-3';}update();});
  document.getElementById('copy-proof').onclick=async()=>{const status=document.getElementById('copy-status');try{await navigator.clipboard.writeText(document.getElementById('lean-proof').textContent);status.textContent='Kopiert.';}catch(e){status.textContent='Kopieren nicht verfügbar; bitte manuell auswählen.';}};
  update();
'''

page = prefix + body + footer + "<script>\n(function(){\n" + script + "\n})();\n</script></body></html>"

page = page.replace("%%ELAB%%", elab).replace("%%TYPE_DEPS%%", type_deps).replace("%%PROOF_DEPS%%", proof_deps).replace("%%REFERENCE_ROWS%%", reference_rows).replace("%%LEAN%%", lean)
out = ROOT / "proofs/xi-phase-laguerre-boundary.html"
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
