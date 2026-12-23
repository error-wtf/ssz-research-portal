#!/usr/bin/env python3
"""Build the individual bilingual RHPhaseParity.A_second research page.

The numerical engine is reused from the reviewed XiPhase.A page, but the
mathematical configuration, second-derivative laboratory, convergence explorer,
proof steps, formal evidence links and scope are individual to A_second.
"""
from pathlib import Path
import hashlib
import html
import json

ROOT = Path(__file__).resolve().parent.parent
EV = ROOT / "data/proof-atlas/evidence/a_second-1c16dda788_0bf3722"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_a_second.jsonl"
record = json.loads(next(line for line in PIN.read_text(encoding="utf-8").splitlines() if line.startswith("{")))
source_record = json.loads((EV / "source-record.json").read_text(encoding="utf-8"))
assert record["name"] == "RHPhaseParity.A_second"
assert source_record["declaration"] == record["name"]
assert source_record["sourceSha256"] == "504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6"
assert source_record["record"]["elaboratedType"] == record["elaboratedType"]
elab = html.escape(record["elaboratedType"])
type_deps = "\n".join(f"<li><code>{html.escape(x)}</code></li>" for x in record["typeDeps"])
proof_deps = "\n".join(f"<li><code>{html.escape(x)}</code></li>" for x in record["proofDeps"])
source_record_hash = hashlib.sha256((EV / "source-record.json").read_bytes()).hexdigest()
reference_path = EV / "numerical-references.json"
references = json.loads(reference_path.read_text(encoding="utf-8"))
reference_script = ROOT / "scripts/reference_xi_phase_a_second.py"
assert references["mpmathDps"] == 60 and len(references["rows"]) == 5
assert references["generatorSha256"] == hashlib.sha256(reference_script.read_bytes()).hexdigest()
reference_rows = "\n".join(
    f"<tr id=\"ref-row-{index}\"><td><code>{html.escape(row['t'])}</code></td><td>{html.escape(row['displayA'])}</td><td>{html.escape(row['displayAp'])}</td><td>{html.escape(row['displayApp'])}</td></tr>"
    for index, row in enumerate(references["rows"])
)

page = r'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico">
<title>RHPhaseParity.A_second – Zweite Ableitung auf der kritischen Geraden</title>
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
<nav class="breadcrumbs small" aria-label="Breadcrumb"><a href="../index.html">Overview</a><span>→</span><a href="../proofs.html">Proofs</a><span>→</span><a href="../proofs.html#domains">Riemann &amp; Zahlentheorie</a><span>→</span><a href="../proof-atlas.html">XiPhase.lean</a><span>→</span><span aria-current="page">RHPhaseParity.A_second</span></nav>
<header id="theorem-detail"><span class="badge">ÖFFENTLICHES THEOREM · KERNEL-EXPORT · COORDINATOR-REPRODUKTION · KEIN RH-BEWEIS</span>
<h1><code>RHPhaseParity.A_second</code></h1>
<p class="muted">Individuelle Theoremseite · beweise@<code>0bf3722</code> · XiPhase.lean:66–72<br>Quell-SHA-256: <code>504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6</code><br>Deklarations-ID: <code>a_second-1c16dda788</code> · Kernel-Name exakt und öffentlich</p>
<p><a href="https://github.com/error-wtf/beweise/blob/0bf3722a4e9bb07344f3b615fa00cf148182b36c/forschung/riemann/xi/XiPhase.lean#L66-L72">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/xi_phase_a_second.jsonl">Kernel-Export</a> · <a href="../data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/evidence-summary.json">Evidence-Summary</a> · <a href="../data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/source-record.json">Source-Record</a> · <a href="../data/proof-atlas/review/xi-phase-a-second.md">Unabhängiger Review</a></p></header>

<section class="panel" id="statement-panel"><h2>1. Frage, exakte Aussage und mathematische Idee</h2>
<p><strong>Welche Frage beantwortet der Satz?</strong> Wie ändert sich die bereits aus <a href="xi-phase-a-derivative.html">A_derivative</a> bekannte erste Ableitung \(A'(t)=-\operatorname{Im}X'(it)\) entlang der reellen Koordinate \(t\)? Die Antwort ist die exakte zweite Kettenregel \(A''(t)=-\operatorname{Re}X''(it)\) für \(A(t)=\operatorname{Re}X(it)\).</p>
<p><strong>Warum relevant?</strong> Der Satz macht aus der punktweisen Ableitungsaussage von <code>A_derivative</code> zunächst eine Funktionsgleichung für <code>deriv A</code> und differenziert diese erneut. <code>laguerre_boundary</code> verwendet anschließend sowohl <code>(A_derivative t).deriv</code> als auch <code>(A_second t).deriv</code>. Das ist ein formaler Baustein für den transversalen Randterm, aber kein Vorzeichen- oder RH-Beweis.</p>
<div class="formula">\[\forall t\in\mathbb R:\qquad \operatorname{HasDerivAt}\nolimits\,(\operatorname{deriv}A)\;\bigl(-\operatorname{Re}(\operatorname{deriv}(\operatorname{deriv}X)(it))\bigr)\;t.\]</div>
<details><summary>Exakter elaborierter Lean-Kernel-Typ</summary><pre>%%ELAB%%</pre></details>
<p><strong>Idee:</strong> Zuerst liefert <code>(A_derivative v).deriv</code> für jedes \(v\) die Gleichung \((\operatorname{deriv}A)(v)=-\operatorname{Im}X'(iv)\). Nach <code>funext</code> wird diese Funktionsgleichung in das Ziel umgeschrieben. Die komplexe Kettenregel wird nun auf \(X'\) statt auf \(X\) angewandt; <code>X_entire.deriv</code> liefert die benötigte Differenzierbarkeit. Die imaginäre Projektion <code>imCLM</code>, die äußere Negation und \(\operatorname{Im}(wI)=\operatorname{Re}w\) erzeugen genau das Minus vor dem Realteil von \(X''\).</p></section>

<section id="visualization"><h2>2. Individuelles interaktives Zweite-Ableitung-Labor</h2><div class="panel" id="lab-panel">
<p>Verändere <strong>t</strong> und <strong>h</strong>. Der Explorer berechnet zwei unabhängige numerische Wege: die zweite Zentraldifferenz \(D_h^2A(t)=(A(t+h)-2A(t)+A(t-h))/h^2\) und die komplexwertige zweite Richtungsdifferenz \(D_h^2X\) in reeller Richtung. Verglichen werden \(D_h^2A\), \(-\operatorname{Re}D_h^2X\), \(\operatorname{Re}(i^2D_h^2X)\) und ihr Residuum. Das ist eine numerische Gegenprobe, <strong>kein Beweis</strong>. ζ und Γ verwenden dieselbe Euler-transformierte η-Reihe (K=60) und Lanczos-/Reflexionsarithmetik wie die geprüfte A-Seite; die mathematische Konfiguration und alle zweite-Ableitungs-Größen sind individuell für diesen Satz.</p>
<div class="controls"><label>t <input id="t" type="range" min="-25" max="25" step="any" value="5"></label><label>log₁₀(h) <input id="logh" type="range" min="-5" max="-1" step="0.1" value="-2"></label></div>
<div class="controls"><button type="button" data-preset="0">t=0</button><button type="button" data-preset="5">t=5</button><button type="button" data-preset="-5">t=−5</button><button type="button" data-preset="14.134725141734695">erste externe Nullstellenordinate</button><button type="button" data-preset="21.022039638771552">zweite externe Nullstellenordinate</button></div>
<svg id="second-plot" viewBox="0 0 720 380" role="img" aria-label="Komplexe Einbettung t nach it und zweite Ableitung mit Rotation i Quadrat">
<rect x="20" y="20" width="680" height="340" fill="#080d18" stroke="#31405e"/>
<line x1="40" y1="190" x2="340" y2="190" stroke="#8ea4c7"/><line x1="190" y1="45" x2="190" y2="335" stroke="#8ea4c7"/>
<text x="45" y="180" class="label">Re z</text><text x="200" y="55" class="label">Im z</text><text x="45" y="355" class="label">v(t)=it; Tangente I</text>
<line id="z-point-line" x1="190" y1="190" x2="190" y2="190" stroke="#49709e" stroke-dasharray="4 4"/><circle id="z-point" cx="190" cy="190" r="7" fill="#78dce8"/>
<line id="tangent-arrow" x1="190" y1="190" x2="190" y2="140" stroke="#ffcc66" stroke-width="3"/><text id="z-label" x="200" y="180" class="label">it</text>
<line x1="380" y1="190" x2="680" y2="190" stroke="#8ea4c7"/><line x1="540" y1="45" x2="540" y2="335" stroke="#8ea4c7"/>
<text x="385" y="180" class="label">Re w</text><text x="550" y="55" class="label">Im w</text><text x="385" y="355" class="label">w=X″(it); iw und i²w=−w; Vektoren normiert</text>
<line id="w-arrow" x1="540" y1="190" x2="540" y2="140" stroke="#ffcc66" stroke-width="3"/><line id="iw-arrow" x1="540" y1="190" x2="590" y2="190" stroke="#78dce8" stroke-width="3"/><line id="rotation-arrow" x1="540" y1="190" x2="490" y2="190" stroke="#7ee2a8" stroke-width="5"/>
<circle cx="540" cy="190" r="4" fill="#8ea4c7"/><text id="w-label" x="550" y="180" class="label">w</text><text id="iw-label" x="590" y="180" class="label">iw</text><text id="rotation-label" x="480" y="225" class="label">i²w</text></svg>
<svg id="h-plot" viewBox="0 0 720 280" role="img" aria-label="Zweite Zentraldifferenz und minus Realteil der zweiten X Ableitung als Funktion von log h">
<rect x="35" y="20" width="650" height="220" fill="#080d18" stroke="#31405e"/><line x1="70" y1="210" x2="650" y2="210" stroke="#8ea4c7"/><line x1="70" y1="40" x2="70" y2="210" stroke="#8ea4c7"/>
<text x="655" y="215" class="label">log₁₀h</text><text id="h-y-label" x="40" y="35" class="label"></text><path id="d2a-curve" fill="none" stroke="#ffcc66" stroke-width="2"/><path id="xpp-curve" fill="none" stroke="#78dce8" stroke-width="2" stroke-dasharray="5 3"/><line id="h-marker" x1="70" y1="40" x2="70" y2="210" stroke="#ff7b72" stroke-dasharray="3 3"/><circle id="h-point" cx="70" cy="100" r="6" fill="#7ee2a8"/></svg>
<pre id="calc" class="viz-output" aria-live="polite"></pre>
<div class="table-wrap"><table><thead><tr><th>h</th><th>D²ₕA</th><th>−Re D²ₕX</th><th>Residuum</th><th>Auswahl</th></tr></thead><tbody id="h-rows"></tbody></table></div>
<p class="small muted">Die zweite Zentraldifferenz hat einen Diskretisierungsfehler der Größe \(O(h^2)\); bei sehr kleinem \(h\) kann die Division durch \(h^2\) Rundung verstärken. Die Tabelle macht beide Effekte beobachtbar. Aus numerischen Vorzeichen oder Näherungen wird kein zusätzlicher formaler Satz abgeleitet.</p></div></section>

<section id="proof-player" class="proof-player" tabindex="0"><h2>3. Individueller mathematischer Proof Player</h2><div class="panel">
<p class="small muted">Sechs autorierte Schritte mit Originalquelltext statt erfundener InfoTree-Zwischenziele. Der Player synchronisiert t und die Hervorhebung; manuelle Laborwerte werden nicht überschrieben.</p>
<div class="controls"><button id="prev" type="button">◀</button><button id="next" type="button">▶</button><button id="play" type="button">Automatisch ▶</button><button id="reset" type="button">↺</button><button id="fullscreen" type="button">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="5" value="0" aria-label="Beweisschritt auswählen">
<article class="step active" id="step-panel-0"><h3>1. Vorheriges Theorem punktweise auswerten</h3><p>Für jedes reelle \(v\) liefert <code>(A_derivative v).deriv</code> die Gleichung \((\operatorname{deriv}A)(v)=-(\operatorname{deriv}X(vI)).im\). Das ist die tatsächliche Vorgängerdependenz, keine Annahme der zu beweisenden zweiten Ableitung.</p><pre>(A_derivative v).deriv</pre></article>
<article class="step" id="step-panel-1"><h3>2. <code>funext</code>: vom Punkt zur Funktionsgleichung</h3><p>Der <code>show</code>-Block beweist mit <code>funext v</code> die Gleichheit der Funktionen <code>deriv A</code> und <code>fun v =&gt; -(deriv X (v*I)).im</code>. Das anschließende <code>rw</code> ersetzt nur die differenzierte Funktion; der Zielkoeffizient bleibt unverändert.</p><pre>  rw [show deriv A = fun v : ℝ =&gt; -(deriv X (v*I)).im by
        funext v; exact (A_derivative v).deriv]</pre></article>
<article class="step" id="step-panel-2"><h3>3. <code>hv</code>: erneute reell-komplexe Einbettung</h3><p>Wie in der ersten Ableitung beschreibt \(v(t)=it\) den Weg in der komplexen Ebene. <code>hasDerivAt_id'</code>, <code>.mul_const I</code> und <code>.comp_ofReal</code> liefern die Tangente \(I\).</p><pre>  have hv := ((hasDerivAt_id' (t:ℂ)).mul_const I).comp_ofReal</pre></article>
<article class="step" id="step-panel-3"><h3>4. <code>hd</code>: Kettenregel für <code>deriv X</code></h3><p>Jetzt wird nicht \(X\), sondern seine Ableitung differenziert. <code>X_entire.deriv (t*I)</code> liefert die Differenzierbarkeit von <code>deriv X</code> in \(it\); <code>.hasDerivAt.comp t hv</code> komponiert diese mit der Einbettung. Der komplexe Faktor enthält \(X''(it)I\).</p><pre>  have hd := (X_entire.deriv (t*I)).hasDerivAt.comp t hv</pre></article>
<article class="step" id="step-panel-4"><h3>5. <code>imCLM</code>, Negation und <code>mul_I_im</code></h3><p>Die stetige lineare Imaginärprojektion wird nach der Kettenregel angewandt und anschließend negiert. <code>mul_I_im</code> verwendet \(\operatorname{Im}(wI)=\operatorname{Re}w\) mit \(w=X''(it)\). Durch die äußere Negation entsteht genau \(-\operatorname{Re}X''(it)\).</p><pre>  simpa only [Function.comp_def, one_mul, imCLM_apply, mul_I_im] using!
    (imCLM.hasFDerivAt.comp_hasDerivAt t hd).neg</pre></article>
<article class="step" id="step-panel-5"><h3>6. Zweite <code>deriv</code>-Folgerung und Konsumenten</h3><p>Aus der <code>HasDerivAt</code>-Aussage folgt \((\operatorname{deriv}(\operatorname{deriv}A))(t)=-\operatorname{Re}X''(it)\). Die frische Kernel-Auswertung nennt <code>laguerre_boundary</code> als direkten Konsumenten und <code>laguerre_limit</code> nur indirekt. Keiner steht in den eigenen proofDeps; <code>A_derivative</code> ist dagegen explizit erforderlich.</p><pre>(A_second t).deriv</pre></article>
<p id="sync-note" class="small muted" aria-live="polite"></p></div></section>

<section><h2>4. Beispiele, Grenzfälle und Gegenproben</h2><div class="grid">
<div class="panel"><h3>Versionierte Coordinator-mpmath-Referenz (60 Dezimalstellen, gerundet)</h3><table><tr><th>t</th><th>A(t)</th><th>A′(t)</th><th>A″(t)=−Re X″(it)</th></tr>%%REFERENCE_ROWS%%</table><p>Die Displaywerte stammen aus der versionierten Datei <a href="../data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/numerical-references.json">numerical-references.json</a>, erzeugt durch <a href="../scripts/reference_xi_phase_a_second.py">reference_xi_phase_a_second.py</a> mit mpmath dps=60 und vor der Browser-Validierung festgelegten t-Werten. Die Browser-QA rechnet unabhängig mit dps=50 nach. Alle Werte sind numerische Beispiele, keine exakten Spezialwert-Theoreme. Die beiden letzten t-Werte sind externe Nullstellenordinaten und keine Nullstellenverifikation durch dieses Repository.</p></div>
<div class="panel"><h3>Grenzfälle und Gegenbeispiele</h3><ul><li><strong>t=0:</strong> Die Referenz gibt \(A'(0)=0\), aber \(A''(0)\approx-0.0229719443\). Die zweite Ableitung verschwindet also nicht allein wegen der ersten.</li><li><strong>t=±5:</strong> Labor und Referenz zeigen denselben Wert für \(A''\), während \(A'\) das Vorzeichen wechselt. Das ist eine numerische Symmetriebeobachtung, kein neuer Formalbeweis.</li><li><strong>h-Grenzfälle:</strong> \(h=10^{-1}\) bis \(10^{-5}\) zeigt Diskretisierungsfehler und mögliche Rundungsverstärkung durch \(h^{-2}\); kein numerischer Grenzübergang ersetzt <code>HasDerivAt</code>.</li><li><strong>Gegenbeispiele:</strong> Es werden keine erfunden. Die isolierte <code>BrokenTarget</code>-Mutation entfernt das Minus vor dem zweiten Realteil und wird vom Compiler abgelehnt. Das ist eine Negativkontrolle des Beweisskripts, kein Gegenbeispiel zum bewiesenen Theorem.</li></ul></div></div></section>

<section><h2>5. Formale Verifikation und tatsächliche Abhängigkeiten</h2><div class="panel"><table><tr><th>Prüfung</th><th>Ergebnis und Grenze</th></tr>
<tr><td>Frische Kompilierung</td><td>Zwei offizielle Läufe; XiCenter, XiTransverse und XiPhase jeweils frisch mit Lean 4.35.0-rc4 und <code>warningAsError=true</code>. Alle sieben Textartefakte sind byte-identisch.</td></tr>
<tr><td>Cache-Grenze</td><td>Die übrigen 20 Module der Import-Closure sind ein hash-gepinnter Abhängigkeitscache aus der Quittung <code>6c34e772…</code>, <strong>kein frisch durchgeführter Gesamt- oder Nanoda-Build</strong>. Die drei frischen olean-Hashes stimmen mit der Quittung überein.</td></tr>
<tr><td>Kernel und Axiome</td><td>trustLevel=0; 15 XiPhase-Konstanten exportiert und target-first sämtlich mit <code>#print axioms</code> geprüft. Ziel: genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; kein <code>sorryAx</code>.</td></tr>
<tr><td>Abhängigkeiten</td><td>74 typeDeps / 148 proofDeps. Required proofDeps umfassen <code>RHPhaseParity.A_derivative</code>, <code>HasDerivAt.deriv</code>, <code>Differentiable.deriv</code>, <code>HasDerivAt.comp_ofReal</code>, <code>HasDerivAt.comp</code>, <code>RHPhaseParity.X_entire</code>, <code>Complex.imCLM</code>, <code>Complex.mul_I_im</code>, <code>HasDerivAt.neg</code> und <code>Complex.re</code>.</td></tr>
<tr><td>Antizirkularität</td><td>Verboten und frisch abwesend: Selbstreferenz <code>A_second</code>, <code>laguerre_boundary</code>, <code>laguerre_limit</code>, RH-Zielaussagen und <code>sorryAx</code>. <code>A_derivative</code> ist eine ältere, separat verifizierte Vorgängerdependenz und kein Konsument dieses Ziels.</td></tr>
<tr><td>Kontrollen</td><td>Zwei byte-identische Kontroll-Läufe: tatsächliche Reapplication, zweite <code>.deriv</code>-Gleichung und unabhängige Kettenregel ohne <code>A_second</code> oder <code>A_derivative</code>; strikte Ablehnung von Vorzeichenmutation und <code>sorry</code>; injiziertes Axiom erkannt und von der Whitelist verworfen.</td></tr>
<tr><td>Review</td><td>Status, Befunde und Hashbindung des unabhängigen Read-only-Reviews stehen im <a href="../data/proof-atlas/review/xi-phase-a-second.md">Review-Dokument</a>. Coordinator-Reproduktion, unabhängiger Review und öffentliche Prüfung werden getrennt ausgewiesen; aus diesem Link allein folgt kein Verdict.</td></tr></table>
<details><summary>Alle 74 typeDeps (maschinell exportiert)</summary><ul>%%TYPE_DEPS%%</ul></details>
<details><summary>Alle 148 proofDeps (maschinell exportiert)</summary><ul>%%PROOF_DEPS%%</ul></details></div></section>

<section><h2>6. Originalquelltext, Historie und wissenschaftliche Grenzen</h2><div class="panel"><button id="copy-proof" type="button">Zielblock kopieren</button> <span id="copy-status" class="small"></span>
<pre id="lean-proof">theorem A_second (t : ℝ) : HasDerivAt (deriv A) (-(deriv (deriv X) (t*I)).re) t := by
  rw [show deriv A = fun v : ℝ =&gt; -(deriv X (v*I)).im by
        funext v; exact (A_derivative v).deriv]
  have hv := ((hasDerivAt_id' (t:ℂ)).mul_const I).comp_ofReal
  have hd := (X_entire.deriv (t*I)).hasDerivAt.comp t hv
  simpa only [Function.comp_def, one_mul, imCLM_apply, mul_I_im] using!
    (imCLM.hasFDerivAt.comp_hasDerivAt t hd).neg</pre>
<p><strong>Historie:</strong> Genau ein ändernder Commit <code>c42650568430f071d653cdee1f5eee939e126c3e</code>; Einführung und HEAD sind byte-identisch. Es gibt keine korrigierte oder widerlegte Frühfassung dieses Zielblocks. <a href="../data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/history-verification.json">History-Nachweis</a>.</p>
<p><strong>Bewiesen:</strong> genau die genannte <code>HasDerivAt</code>-Aussage für jedes reelle t unter den importierten Definitionen, <code>X_entire</code> und dem Vorgängertheorem <code>A_derivative</code>. <strong>Nicht bewiesen:</strong> RH, das offene Vorzeichentor <code>rh_of_P_region</code>, ein positives Laguerre-Vorzeichen, M1/T09, SSZ oder eine empirische physikalische Aussage. Numerische Übereinstimmung ist keine Verallgemeinerung und kein unabhängiger Naturgesetz-Nachweis.</p>
<p><strong>Weiterführend:</strong> <a href="xi-phase-a.html">A – individuelle Definitionsseite</a>; <a href="xi-phase-a-derivative.html">A_derivative – individuelle Theoremseite</a>; <a href="https://github.com/error-wtf/beweise/blob/0bf3722a4e9bb07344f3b615fa00cf148182b36c/forschung/riemann/xi/XiPhase.lean#L85-L93">laguerre_boundary – Originalquelle</a>. Für laguerre_boundary wird hier keine bereits vorhandene individuelle Kuration behauptet.</p></div></section>

<section lang="en" id="english"><h2>7. Complete English mathematical version</h2><div class="panel">
<h3>Statement and meaning</h3><p>For every real \(t\), with \(A(t)=\operatorname{Re}X(it)\), the theorem states <code>HasDerivAt (deriv A) (-(deriv (deriv X) (t*I)).re) t</code>. In ordinary notation, \(A''(t)=-\operatorname{Re}X''(it)\). It differentiates the first-derivative identity supplied by <code>A_derivative</code> and is a formal prerequisite of <code>laguerre_boundary</code>, not a proof of RH or of any sign hypothesis.</p>
<h3>Exact elaborated type</h3><pre>%%ELAB%%</pre>
<h3>Complete derivation</h3><ol><li><strong>Previous theorem pointwise:</strong> For every real \(v\), <code>(A_derivative v).deriv</code> gives \((\operatorname{deriv}A)(v)=-\operatorname{Im}X'(iv)\). This is an actual preceding dependency, not an assumption of the desired second derivative.</li><li><strong>Function extensionality:</strong> <code>funext v</code> turns those pointwise equalities into <code>deriv A = fun v =&gt; -(deriv X (v*I)).im</code>. The following <code>rw</code> rewrites only the function being differentiated.</li><li><strong>Embedding tangent:</strong> For \(v(t)=it\), <code>hasDerivAt_id'</code>, <code>.mul_const I</code> and <code>.comp_ofReal</code> prove that the real-to-complex embedding has derivative \(I\).</li><li><strong>Chain rule for the derivative:</strong> <code>X_entire.deriv (t*I)</code> supplies differentiability of <code>deriv X</code>, not merely of X. <code>.hasDerivAt.comp t hv</code> composes it with the embedding, producing the factor \(X''(it)I\).</li><li><strong>Imaginary projection and negation:</strong> <code>imCLM.hasFDerivAt.comp_hasDerivAt</code> applies the continuous imaginary projection and <code>.neg</code> applies the outer negation. Simplification with <code>mul_I_im</code> uses \(\operatorname{Im}(wI)=\operatorname{Re}w\), exactly yielding \(-\operatorname{Re}X''(it)\).</li><li><strong>Consequence and consumers:</strong> <code>.deriv</code> gives \((\operatorname{deriv}(\operatorname{deriv}A))(t)=-\operatorname{Re}X''(it)\). Fresh kernel dependencies identify laguerre_boundary as direct consumer and laguerre_limit as indirect. Neither occurs in the target's own proof dependencies; A_derivative is required and preceding.</li></ol>
<h3>Interactive laboratory and edge cases</h3><p>The laboratory above is language-independent. Varying \(t\) changes the point \(it\), the numerical second-derivative vector \(w\), its rotations \(iw\) and \(i^2w=-w\), both second-difference estimates and their residual. Varying \(h\) exposes the \(O(h^2)\) truncation error and possible roundoff amplification by \(h^{-2}\). The complex-plane arrows are normalized only for display; all printed numbers are unnormalized floating-point approximations. At \(t=0\), the reference has \(A'(0)=0\) but nonzero \(A''(0)\). At \(t=\pm5\), the displayed second derivatives agree while the first derivatives change sign; these are numerical observations, not new formal theorems. Presets at external zero ordinates provide examples, not zero verification. No counterexamples are invented; the sign-mutated BrokenTarget is solely a rejected compiler control.</p>
<h3>Verification, provenance and limits</h3><p>Two official runs freshly compile XiCenter, XiTransverse and XiPhase with warnings as errors and all seven text artifacts are byte-identical. The other 20 modules are a hash-pinned dependency cache, not a fresh whole-repository or Nanoda rebuild. The trustLevel-0 export covers 15 constants; target-first axiom probes cover all 15 and report only Classical.choice, Quot.sound and propext. There are 74 type dependencies and 148 proof dependencies. Two control runs verify actual reapplication, the second deriv equality, an independent chain rule without A_second or A_derivative, strict rejection of sorry and of the sign mutation, and rejection of an injected axiom. The source block is bound to commit <code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code>, lines 66–72, SHA-256 <code>504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6</code>. Its only changing commit is <code>c42650568430f071d653cdee1f5eee939e126c3e</code>, byte-identical to HEAD.</p>
<p><strong>Scope:</strong> Zero fitting and anti-circularity apply to the evidence, not to numerical parameter fitting. No RH, sign-gate, M1/T09, SSZ, physical or empirical closure is claimed. Numerical agreement is not a proof. The linked review document records the actual verdict, findings and hash binding; coordinator reproduction, independent read-only review and public verification are separate evidence levels, and the link alone implies no verdict.</p></div></section>
</main>
<footer class="footer"><div class="footer-inner"><div><strong>Segmented Spacetime Research Portal</strong><p>Static, provenance-first documentation generated from the public SSZ research corpus. No trackers, database, backend, or browser token.</p></div><div><strong>Research</strong><p><a href="../theory.html">Theory</a><br><a href="../tests.html">Tests</a><br><a href="../repositories.html">Repositories</a></p></div><div><strong>Integrity</strong><p><a href="../reproducibility.html">Reproducibility</a><br><a href="../SCIENTIFIC_SCOPE.md">Scientific scope</a><br><a href="../CONFLICT_REPORT.md">Conflict report</a></p></div></div></footer>
<script>
(function(){
  const tInput=document.getElementById('t'),hInput=document.getElementById('logh'),player=document.getElementById('proof-player');
  let manual=false,currentStep=0;const K=60;
  function c(re,im){return {re:re,im:im};}
  const C={add:(a,b)=>c(a.re+b.re,a.im+b.im),sub:(a,b)=>c(a.re-b.re,a.im-b.im),mul:(a,b)=>c(a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re),div:(a,b)=>{const d=b.re*b.re+b.im*b.im;return c((a.re*b.re+a.im*b.im)/d,(a.im*b.re-a.re*b.im)/d);},scale:(a,s)=>c(a.re*s,a.im*s),exp:a=>{const e=Math.exp(a.re);return c(e*Math.cos(a.im),e*Math.sin(a.im));},log:a=>c(Math.log(Math.hypot(a.re,a.im)),Math.atan2(a.im,a.re)),pow:(a,b)=>C.exp(C.mul(b,C.log(a)))};
  function csin(a){const d=C.sub(C.exp(c(-a.im,a.re)),C.exp(c(a.im,-a.re)));return c(d.im/2,-d.re/2);}
  const LANCZOS=[0.99999999999980993,676.5203681218851,-1259.1392167224028,771.32342877765313,-176.61502916214059,12.507343278686905,-0.13857109526572012,9.9843695780195716e-6,1.5056327351493116e-7];
  function cgamma(z){if(z.re<0.5){const s=csin(c(Math.PI*z.re,Math.PI*z.im)),g=cgamma(c(1-z.re,-z.im));return C.div(c(Math.PI,0),C.mul(s,g));}const zz=c(z.re-1,z.im);let x=c(LANCZOS[0],0);for(let i=1;i<9;i++)x=C.add(x,C.div(c(LANCZOS[i],0),c(zz.re+i,zz.im)));const t=c(zz.re+7.5,zz.im),tp=C.pow(t,c(zz.re+0.5,zz.im)),et=C.exp(c(-t.re,-t.im));return C.scale(C.mul(C.mul(tp,et),x),Math.sqrt(2*Math.PI));}
  function ceta(s){let row=[];for(let n=0;n<=K;n++)row.push(C.pow(c(n+1,0),c(-s.re,-s.im)));let eta=c(0,0),weight=0.5;for(let k=0;k<=K;k++){eta=C.add(eta,C.scale(row[0],weight));weight*=-0.5;const next=[];for(let n=0;n<row.length-1;n++)next.push(C.sub(row[n+1],row[n]));row=next;}return eta;}
  function czeta(s){const eta=ceta(s),twoPow=C.pow(c(2,0),c(1-s.re,-s.im));return C.div(eta,C.sub(c(1,0),twoPow));}
  function cxi(s){const half=C.scale(C.mul(s,C.sub(s,c(1,0))),0.5),piPow=C.exp(C.scale(c(-s.re/2,-s.im/2),Math.log(Math.PI))),g=cgamma(c(s.re/2,s.im/2)),z=czeta(s);return C.mul(C.mul(C.mul(half,piPow),g),z);}
  function xiAt(t){return cxi(c(0.5,t));}
  function fmt(v){if(!isFinite(v))return String(v);if(v!==0&&Math.abs(v)<1e-4||Math.abs(v)>=1e5)return v.toExponential(9);return v.toFixed(12);}
  function evaluate(t,h){
    const v=xiAt(t),ap=xiAt(t+h),am=xiAt(t-h),d2A=(ap.re-2*v.re+am.re)/(h*h);
    const xp=cxi(c(0.5+h,t)),xm=cxi(c(0.5-h,t));
    const Xpp=C.scale(C.sub(C.add(xp,xm),C.scale(v,2)),1/(h*h));
    const minusReXpp=-Xpp.re,i2w=C.mul(c(0,1),C.mul(c(0,1),Xpp));
    return {t,h,A:v.re,Im:v.im,d2A,Xpp,minusReXpp,rotatedRe:i2w.re,residual:d2A-minusReXpp,ReXpp:Xpp.re,ImXpp:Xpp.im};
  }
  function arrow(id,x2,y2){const el=document.getElementById(id);el.setAttribute('x2',x2.toFixed(2));el.setAttribute('y2',y2.toFixed(2));}
  function updateComplex(e){
    const zY=190-Math.max(-120,Math.min(120,e.t*6));document.getElementById('z-point').setAttribute('cy',zY);document.getElementById('z-point-line').setAttribute('y2',zY);arrow('tangent-arrow',190,zY-45);document.getElementById('z-label').setAttribute('y',zY-10);document.getElementById('z-label').textContent='it, t='+fmt(e.t);
    const w=e.Xpp,scale=70/Math.max(0.000001,Math.hypot(w.re,w.im)),wx=540+w.re*scale,wy=190-w.im*scale,iw=C.mul(c(0,1),w),ix=540+iw.re*scale,iy=190-iw.im*scale,i2w=C.mul(c(0,1),iw),jx=540+i2w.re*scale,jy=190-i2w.im*scale;
    arrow('w-arrow',wx,wy);arrow('iw-arrow',ix,iy);arrow('rotation-arrow',jx,jy);
    document.getElementById('w-label').setAttribute('x',wx+5);document.getElementById('w-label').setAttribute('y',wy-5);document.getElementById('iw-label').setAttribute('x',ix+5);document.getElementById('iw-label').setAttribute('y',iy-5);document.getElementById('rotation-label').setAttribute('x',jx+5);document.getElementById('rotation-label').setAttribute('y',jy+15);
  }
  function updateHPlot(t,currentH,current){
    const samples=[];for(let i=0;i<=16;i++){const lh=-5+i*0.25,h=Math.pow(10,lh),e=evaluate(t,h);samples.push({lh,h,d2A:e.d2A,xpp:e.minusReXpp});}
    const vals=samples.flatMap(e=>[e.d2A,e.xpp]);let lo=Math.min(...vals),hi=Math.max(...vals),pad=(hi-lo)*0.1||Math.max(1e-6,Math.abs(hi)*0.1);lo-=pad;hi+=pad;const X=lh=>70+(lh+5)/4*580,Y=v=>210-(v-lo)/(hi-lo)*170;
    function path(key){return samples.map((e,i)=>(i?'L':'M')+X(e.lh).toFixed(2)+' '+Y(e[key]).toFixed(2)).join(' ');}
    document.getElementById('d2a-curve').setAttribute('d',path('d2A'));document.getElementById('xpp-curve').setAttribute('d',path('xpp'));const lh=Math.log10(currentH),x=X(lh);document.getElementById('h-marker').setAttribute('x1',x);document.getElementById('h-marker').setAttribute('x2',x);document.getElementById('h-point').setAttribute('cx',x);document.getElementById('h-point').setAttribute('cy',Y(current.d2A));document.getElementById('h-y-label').textContent='gelb: D²A; cyan gestrichelt: −Re D²X; Bereich '+fmt(lo)+' … '+fmt(hi);
  }
  function updateTable(t){
    const body=document.getElementById('h-rows');body.textContent='';[1e-1,1e-2,1e-3,1e-4,1e-5].forEach(h=>{const e=evaluate(t,h),tr=document.createElement('tr');[fmt(h),fmt(e.d2A),fmt(e.minusReXpp),fmt(e.residual)].forEach(v=>{const td=document.createElement('td');td.textContent=v;tr.appendChild(td);});const td=document.createElement('td'),button=document.createElement('button');button.type='button';button.textContent='h wählen';button.dataset.h=String(h);button.onclick=()=>{hInput.value=String(Math.log10(h));manual=true;update();};td.appendChild(button);tr.appendChild(td);body.appendChild(tr);});
  }
  const notes=['A_derivative punktweise: die erste Ableitung ist bereits bewiesen.','funext und rw: die erste Ableitung wird zur Funktionsgleichung.','hv: Die Tangente der Einbettung ist I.','hd: X_entire.deriv und die Kettenregel für deriv X.','imCLM, neg und mul_I_im erzeugen genau minus Re X″.','Zweite deriv-Folgerung und tatsächliche Konsumenten; kein RH-Schluss.'];
  function update(){
    const t=Number(tInput.value),h=Math.pow(10,Number(hInput.value));
    if(!Number.isFinite(t)||!Number.isFinite(h)||h<=0){document.getElementById('calc').textContent='Ungültige Eingabe: t muss endlich und h positiv endlich sein.';return;}
    const e=evaluate(t,h);updateComplex(e);updateHPlot(t,h,e);updateTable(t);document.getElementById('calc').textContent='t='+String(Number(t.toPrecision(12)))+'\nh='+fmt(h)+'\nA(t)='+fmt(e.A)+'\nZweiteZentraldifferenz='+fmt(e.d2A)+'\nminusReXpp='+fmt(e.minusReXpp)+'\nRe(i^2Xpp)='+fmt(e.rotatedRe)+'\nResiduum='+fmt(e.residual)+'\nRe Xpp='+fmt(e.ReXpp)+'\nIm Xpp='+fmt(e.ImXpp)+'\nIm ξ(½+it)='+fmt(e.Im);
    for(let i=0;i<6;i++)document.getElementById('step-panel-'+i).style.borderColor=i===currentStep?'#78dce8':'#31405e';document.getElementById('sync-note').textContent=notes[currentStep]+(manual?' Manuelle Parameter bleiben erhalten.':' Player-Preset aktiv.');
  }
  tInput.oninput=()=>{manual=true;update();};hInput.oninput=()=>{manual=true;update();};document.querySelectorAll('[data-preset]').forEach(b=>b.onclick=()=>{tInput.value=b.dataset.preset;manual=true;update();});
  player.addEventListener('proofstep',event=>{const detail=event.detail||{},requested=Number.isInteger(detail.index)?detail.index:0;currentStep=Math.max(0,Math.min(5,requested));if(!manual){tInput.value=String([5,5,5,5,5,-5][currentStep]);hInput.value='-2';}update();});
  document.getElementById('copy-proof').onclick=async()=>{const status=document.getElementById('copy-status');try{await navigator.clipboard.writeText(document.getElementById('lean-proof').textContent);status.textContent='Kopiert.';}catch(e){status.textContent='Kopieren nicht verfügbar; bitte manuell auswählen.';}};
  update();
})();
</script></body></html>'''
page = page.replace("%%ELAB%%", elab).replace("%%TYPE_DEPS%%", type_deps).replace("%%PROOF_DEPS%%", proof_deps).replace("%%REFERENCE_ROWS%%", reference_rows)
out = ROOT / "proofs/xi-phase-a-second.html"
out.write_text(page, encoding="utf-8")
print("PAGE", out)
print("PAGE_SHA256", hashlib.sha256(out.read_bytes()).hexdigest())
print("SOURCE_RECORD_SHA256", source_record_hash)
print("BYTES", out.stat().st_size)
