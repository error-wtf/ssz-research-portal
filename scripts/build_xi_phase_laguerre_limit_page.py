#!/usr/bin/env python3
"""Build the individual bilingual RHPhaseParity.laguerre_limit research page.

The complex xi engine is embedded for reproducibility (verbatim from the
published laguerre_boundary page). The quotient laboratory (Q(u,t)=P(u,t)/u
against the limit value T(t)=A'(t)^2-A(t)A''(t), two-sided punctured at u=0),
proof steps, formal evidence links and scope are individual to laguerre_limit
and use the shared native portal shell. The laboratory consumes the numerical
references frozen before browser validation; internal derivative steps
h1=h2=1e-3 were chosen empirically against those references (max axis error
~1e-9, max quotient error ~1.1e-9 absolute over all 50 fixed (t,u) points).
"""
from pathlib import Path
import hashlib
import html
import json
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
EV = ROOT / "data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_laguerre_limit.jsonl"
record = json.loads(next(line for line in PIN.read_text(encoding="utf-8").splitlines() if line.startswith("{")))
source_record = json.loads((EV / "source-record.json").read_text(encoding="utf-8"))
assert record["name"] == "RHPhaseParity.laguerre_limit"
assert source_record["declaration"] == record["name"]
assert source_record["sourceSha256"] == "504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6"
assert source_record["record"]["elaboratedType"] == record["elaboratedType"]
assert source_record["record"]["typeDepCount"] == 44 and source_record["record"]["proofDepCount"] == 110
elab = html.escape(record["elaboratedType"])
type_deps = "\n".join(f"<li><code>{html.escape(x)}</code></li>" for x in record["typeDeps"])
proof_deps = "\n".join(f"<li><code>{html.escape(x)}</code></li>" for x in record["proofDeps"])
source_record_hash = hashlib.sha256((EV / "source-record.json").read_bytes()).hexdigest()
reference_path = EV / "numerical-references.json"
references = json.loads(reference_path.read_text(encoding="utf-8"))
reference_script = ROOT / "scripts/reference_xi_phase_laguerre_limit.py"
assert references["unit"] == "laguerre_limit-c24fe88703"
assert references["mpmathDps"] == 60 and len(references["rows"]) == 5
assert references["fixedInputs"]["fitting"] is False
assert references["generatorSha256"] == hashlib.sha256(reference_script.read_bytes()).hexdigest()
assert all(len(row["quotients"]) == 10 for row in references["rows"])
reference_rows = "\n".join(
    f"<tr id=\"ref-row-{index}\"><td><code>{html.escape(row['t'])}</code></td><td>{html.escape(row['displayA'])}</td><td>{html.escape(row['displayA1'])}</td><td>{html.escape(row['displayA2'])}</td><td>{html.escape(row['displayTarget'])}</td><td>{html.escape(row['displayQuotientSmallest'])}</td><td><code>{html.escape(row['pAxisValue'])}</code></td></tr>"
    for index, row in enumerate(references["rows"])
)
source_lines = (ROOT.parent / "beweise-repo/forschung/riemann/xi/XiPhase.lean").read_text(encoding="utf-8").splitlines()
lean = html.escape("\n".join(source_lines[93:98]))
assert source_lines[93] == "theorem laguerre_limit (t : ℝ) :"
assert source_lines[97].strip() == "(laguerre_boundary t).tendsto_slope_zero"

prefix = r'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico">
<title>RHPhaseParity.laguerre_limit – Grenzwert des Differenzenquotienten P(u,t)/u an der Symmetrieachse</title>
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
<nav class="breadcrumbs small" aria-label="Breadcrumb"><a href="../index.html">Overview</a><span>→</span><a href="../proofs.html">Proofs</a><span>→</span><a href="../proofs.html#domains">Riemann &amp; Zahlentheorie</a><span>→</span><a href="../proof-atlas.html">XiPhase.lean</a><span>→</span><span aria-current="page">RHPhaseParity.laguerre_limit</span></nav>
<header id="theorem-detail"><span class="badge">ÖFFENTLICHES THEOREM · KERNEL-EXPORT · COORDINATOR-REPRODUKTION · KEIN RH-BEWEIS</span>
<h1><code>RHPhaseParity.laguerre_limit</code></h1>
<p class="muted">Individuelle Theoremseite · beweise@<code>0bf3722</code> · XiPhase.lean:94–98<br>Quell-SHA-256 (gesamte Datei): <code>504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6</code> · Zielblock 94–98 (274 Bytes): <code>8a8a4629dd673c94d3b30844f89e267f5a23bacc3ade9bea2b713ad09d413085</code><br>Deklarations-ID: <code>laguerre_limit-c24fe88703</code> · Kernel-Name exakt und öffentlich</p>
<p><a href="https://github.com/error-wtf/beweise/blob/0bf3722a4e9bb07344f3b615fa00cf148182b36c/forschung/riemann/xi/XiPhase.lean#L94-L98">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/xi_phase_laguerre_limit.jsonl">Kernel-Export</a> · <a href="../data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722/evidence-summary.json">Evidence-Summary</a> · <a href="../data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722/source-record.json">Source-Record</a> · <a href="../data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722/numerical-references.json">Numerik-Referenzen</a> · Unabhängiger Review: <strong>ausstehend</strong> (Coordinator-Reproduktion ist davon getrennt auszuweisen)</p></header>

'''

body = r'''<section class="panel" id="statement-panel"><h2>1. Frage, exakte Aussage und mathematische Idee</h2>
<p><strong>Welche Frage beantwortet der Satz?</strong> Wie verhält sich der Quotient \(Q(u,t)=P(u,t)/u\) der transversalen Zählerfunktion \(P\) bei \(u\to0\) (punktiert, also \(u\neq0\))? <code>laguerre_limit</code> beweist: \(Q(u,t)\) konvergiert zweiseitig gegen \(T(t)=A'(t)^2-A(t)\,A''(t)\) mit der Achsenfunktion \(A(t)=\operatorname{Re}X(it)\).</p>
<p><strong>Warum relevant?</strong> Weil \(P(0,t)=0\) gilt (<code>P_axis</code>, bewiesen in XiTransverse über <code>P_horizontal</code> und das gerade \(X\)), ist \(P(u,t)/u\) exakt der Differenzenquotient \((P(u,t)-P(0,t))/(u-0)\) an der Stelle \(0\). Der Satz macht damit den Grenzwert des Differenzenquotienten explizit: er ist die Ableitung aus <code>laguerre_boundary</code>, also \(A'^2-A\,A''\). Das ist eine Grenzwert-/Ableitungsidentität, <strong>keine</strong> Vorzeichenaussage über \(A'^2-A\,A''\), keine Nullstellenlokalisierung und kein RH-Beweis.</p>
<div class="formula">\[\forall t\in\mathbb R:\qquad \operatorname{Tendsto}\nolimits\,(u\mapsto P(u,t)/u)\;(\mathcal N[\neq]\,0)\;\bigl(\mathcal N\,(A'(t)^2-A(t)\,A''(t))\bigr).\]</div>
<details><summary>Exakter elaborierter Lean-Kernel-Typ</summary><pre>%%ELAB%%</pre></details>
<p><strong>Beweisidee:</strong> <code>(laguerre_boundary t).tendsto_slope_zero</code> wandelt die <code>HasDerivAt</code>-Aussage des Vorgängers an der Stelle \(0\) in den Grenzwert des Steigungsquotienten um. <code>simpa only [zero_add, P_axis, sub_zero, smul_eq_mul, div_eq_inv_mul]</code> kollabiert dann Zähler \(P(u,t)-P(0,t)\) zu \(P(u,t)\) (wegen <code>P_axis</code>) und Nenner \(u-0\) zu \(u\) und formt die smul/div-Darstellung in die einfache Division \(P(u,t)/u\) um. Die Kontrollseite beweist zusätzlich <code>target_limit_unique</code>: der Grenzwert ist auch \(\operatorname{deriv}(u\mapsto P(u,t))\,0\).</p></section>

<section id="visualization"><h2>2. Individuelles interaktives Quotienten-Labor</h2><div class="panel" id="lab-panel">
<p>Verändere <strong>t</strong> und <strong>u</strong> (Betrag über log₁₀|u|, Vorzeichen über die ±-Taste). Der Explorer berechnet am Punkt \(s=\tfrac12+u+it\) die Werte \(X\) und \(X'\) numerisch (zentrale Differenz mit festem internem Schritt \(h=10^{-3}\)) und daraus \(P(u,t)=\operatorname{Re}(X'\overline{X})\), den Quotienten \(Q(u,t)=P(u,t)/u\) sowie am Achsenpunkt \(A(t)\), \(A'(t)\), \(A''(t)\) und das Ziel \(T(t)=A'(t)^2-A(t)A''(t)\). Der Konvergenzplot zeigt \(Q\) über \(\log_{10}|u|\) gegen die Zielgerade \(T(t)\). Weil \(P\) in \(x\) ungerade ist (<code>P_horizontal</code)), gilt mathematisch exakt \(Q(u,t)=Q(-u,t)\) — der Plot zeigt die Kurve für \(u>0\); die unabhängigen numerischen Auswertungen beider Vorzeichen unterscheiden sich nur um ihren jeweiligen Rundungsfehler (Größenordnung \(10^{-10}\) bei \(|u|=10^{-4}\)). Das Residuum skaliert mathematisch wie \(u^2\) (denn \(P''(0)=0\) folgt aus der Ungeradheit). Das ist eine numerische Illustration, <strong>kein Beweis</strong>. ζ und Γ verwenden dieselbe Euler-transformierte η-Reihe (K=60) und Lanczos-/Reflexionsarithmetik wie die geprüften XiPhase-Seiten.</p>
<div class="controls"><label>t <input id="t" type="range" min="-35" max="35" step="any" value="0"></label><label>log₁₀|u| <input id="logu" type="range" min="-5" max="0" step="0.1" value="-3"></label><button id="usign" type="button">Vorzeichen: +</button></div>
<div class="controls"><button type="button" data-t="0">t=0</button><button type="button" data-t="1">t=1</button><button type="button" data-t="-2.5">t=−2,5</button><button type="button" data-t="14.134725141734695">nullstellennah</button><button type="button" data-t="30">t=30</button></div>
<svg id="u-plot" class="plot" viewBox="0 0 720 300" role="img" aria-label="Quotient Q(u,t) als Funktion von log10|u| gegen den Grenzwert T(t)">
<rect x="35" y="20" width="650" height="230" fill="#080d18" stroke="#31405e"/><line x1="70" y1="230" x2="650" y2="230" stroke="#8ea4c7"/><line x1="70" y1="40" x2="70" y2="230" stroke="#8ea4c7"/>
<text x="655" y="235" class="label">log₁₀|u|</text><text id="u-y-label" x="40" y="35" class="label"></text><path id="q-curve" fill="none" stroke="#ffcc66" stroke-width="2"/><line id="target-line" x1="70" y1="100" x2="650" y2="100" stroke="#78dce8" stroke-width="2" stroke-dasharray="5 3"/><line id="u-marker" x1="70" y1="40" x2="70" y2="230" stroke="#ff7b72" stroke-dasharray="3 3"/><circle id="u-point" cx="70" cy="100" r="6" fill="#7ee2a8"/></svg>
<pre id="calc" class="viz-output" aria-live="polite"></pre>
<div class="table-wrap"><table><thead><tr><th>u (fixiert)</th><th>Quotient Q(u,t)</th><th>Ziel T(t)</th><th>Residuum</th><th>Auswahl</th></tr></thead><tbody id="u-rows"></tbody></table></div>
<p class="small muted">Der interne Ableitungsschritt ist fest \(h=10^{-3}\) (für \(X'\) und \(X''\)); er wurde empirisch gegen die eingefrorenen 60-dps-Referenzen gewählt (maximaler Achsenfehler ≈ \(10^{-9}\), maximaler Quotientenfehler ≈ \(1{,}1\cdot10^{-9}\) absolut über alle 50 festen \((t,u)\)-Punkte). Ehrliche Einordnung: \(h\) ist ein klassischer numerischer Differenzenschritt (Abwägung zwischen Abschneide- und Rundungsfehler), der gegen unabhängig berechnete analytische 60-dps-Referenzen verifiziert wurde — kein Modellparameter, der an zu erklärende Beobachtungsdaten angepasst wurde; die formale Beweiskette und ihre Verifikation hängen nicht von \(h\) ab. Das Labor-Residuum enthält daher zusätzlich den Doppelpräzisions-Rundungsfehler der \(X'\)-Approximation, der wie \(1/|u|\) verstärkt wird und bei \(|u|=10^{-4}\) größenordnungsmäßig \(10^{-9}\) erreicht — er dominiert dort das wahre mathematische \(O(u^2)\)-Residuum (≈ \(5\cdot10^{-12}\)), das in den versionierten 60-dps-Referenzen sichtbar ist. Unter \(|u|\approx10^{-5}\) wird die Anzeige rundungsdominiert. \(P(0,t)\) wird numerisch als \(\approx10^{-13}\) angezeigt und illustriert nur das bewiesene <code>P_axis</code>. Aus numerischen Vorzeichen oder Näherungen wird kein zusätzlicher formaler Satz abgeleitet.</p></div></section>

<section id="proof-player" class="proof-player" tabindex="0"><h2>3. Individueller mathematischer Proof Player</h2><div class="panel">
<p class="small muted">Sechs autorierte Schritte mit Originalquelltext statt erfundener InfoTree-Zwischenziele. Der Player synchronisiert die Hervorhebung und geeignete Laborparameter; manuelle Werte werden nicht überschrieben.</p>
<div class="controls"><button id="prev" type="button">◀</button><button id="next" type="button">▶</button><button id="play" type="button">Automatisch ▶</button><button id="reset" type="button">↺</button><button id="fullscreen" type="button">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="5" value="0" aria-label="Beweisschritt auswählen">
<article class="step active" id="step-panel-0"><h3>1. <code>laguerre_boundary t</code>: die Ableitung an der Achse</h3><p>Der bereits individuell dokumentierte Vorgänger liefert \(\operatorname{HasDerivAt}(u\mapsto P(u,t))\;T(t)\;0\) mit \(T(t)=A'(t)^2-A(t)A''(t)\) — die Ableitung von \(P(\cdot,t)\) an der Stelle \(0\).</p><pre>theorem laguerre_boundary (t : ℝ) :
    HasDerivAt (fun u =&gt; P u t)
      (deriv A t ^ 2 - A t * deriv (deriv A) t) 0 := by ...</pre></article>
<article class="step" id="step-panel-1"><h3>2. <code>.tendsto_slope_zero</code>: Ableitung wird Steigungsgrenzwert</h3><p><code>HasDerivAt.tendsto_slope_zero</code> formt die Ableitung an der Stelle \(0\) in den Grenzwert des Steigungsquotienten \((P(u,t)-P(0,t))/(u-0)\) für \(u\to0\) auf der punktierten Umgebung \(\mathcal N[\neq]\,0\) um.</p><pre>    (laguerre_boundary t).tendsto_slope_zero</pre></article>
<article class="step" id="step-panel-2"><h3>3. <code>P_axis</code>: der Zähler kollabiert</h3><p><code>P_axis</code> (XiTransverse) beweist \(P\,0\,t=0\) — über <code>P_horizontal</code> (\(P\) ist ungerade in \(x\)) und das gerade \(X\) (<code>X_neg</code>: \(X(-z)=X(z)\) via \(\xi(1-s)=\xi(s)\)). Damit wird \(P(u,t)-P(0,t)\) zu \(P(u,t)\): der Steigungsquotient <em>ist</em> der Differenzenquotient.</p><pre>  simpa only [zero_add, P_axis, sub_zero, smul_eq_mul, div_eq_inv_mul] using!</pre></article>
<article class="step" id="step-panel-3"><h3>4. <code>sub_zero</code> und <code>zero_add</code>: der Nenner kollabiert</h3><p><code>sub_zero</code> schreibt \(u-0\) zu \(u\) um; <code>zero_add</code> kollabiert verbleibende \(0+u\)-Terme. Der Nenner des Steigungsquotienten ist damit genau \(u\).</p><pre>  simpa only [zero_add, P_axis, sub_zero, ...</pre></article>
<article class="step" id="step-panel-4"><h3>5. <code>smul_eq_mul</code> und <code>div_eq_inv_mul</code>: die Division</h3><p>Die Steigungsformel verwendet skalares Multiplizieren mit dem Inversen; <code>smul_eq_mul</code> und <code>div_eq_inv_mul</code> formen sie in die gewöhnliche reelle Division \(P(u,t)/u\) um — exakt die Funktion aus der Theorem-Aussage. Ehrliche Präzisierung: <code>smul_eq_mul</code> steht in der simpa-Quellliste, feuert im elaborierten Beweisterm aber nicht (es fehlt in den 110 proofDeps); die Normalform wird von den übrigen Lemmata erreicht.</p><pre>  simpa only [..., smul_eq_mul, div_eq_inv_mul] using!</pre></article>
<article class="step" id="step-panel-5"><h3>6. Resultat, Kontrolle und Antizirkularität</h3><p>Der Grenzwert ist exakt der Ableitungswert des Vorgängers; die Kontrolle <code>target_limit_unique</code> identifiziert ihn zusätzlich mit \(\operatorname{deriv}(u\mapsto P(u,t))\,0\). <code>laguerre_limit</code> routet nachweislich durch <code>laguerre_boundary</code> (in proofDeps), während <code>laguerre_boundary</code> <code>laguerre_limit</code> in keinen eigenen proofDeps/typeDeps referenziert — Antizirkularität in beiden Richtungen; <code>laguerre_limit</code> hat im Export keine Konsumenten, keine Selbstreferenz, kein RH-Ziel, kein <code>sorryAx</code>.</p><pre>      (𝓝 (deriv A t ^ 2 - A t * deriv (deriv A) t)) := by
  simpa only [zero_add, P_axis, sub_zero, smul_eq_mul, div_eq_inv_mul] using!
    (laguerre_boundary t).tendsto_slope_zero</pre></article>
<p id="sync-note" class="small muted" aria-live="polite"></p></div></section>

<section><h2>4. Beispiele, Grenzfälle und Gegenproben</h2><div class="grid">
<div class="panel"><h3>Versionierte Coordinator-mpmath-Referenz (60 Dezimalstellen, gerundet)</h3><table><tr><th>t</th><th>A(t)</th><th>A′(t)</th><th>A″(t)</th><th>T(t)=A′²−A·A″</th><th>Q(10⁻⁴,t)</th><th>P(0,t) numerisch</th></tr>%%REFERENCE_ROWS%%</table><p>Die Displaywerte stammen aus <a href="../data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722/numerical-references.json">numerical-references.json</a>, erzeugt durch <a href="../scripts/reference_xi_phase_laguerre_limit.py">reference_xi_phase_laguerre_limit.py</a> mit mpmath dps=60 und vor der Browser-Validierung festgelegten t- und u-Werten (zweiseitig ±1 … ±10⁻⁴). Die Browser-QA rechnet unabhängig mit dps=50 nach. Alle Werte sind numerische Beispiele, keine exakten Spezialwert-Theoreme; <code>P(0,t)</code> liegt auf Roundoff-Niveau und illustriert nur das bewiesene <code>P_axis</code>.</p></div>
<div class="panel"><h3>Grenzfälle und Gegenbeispiele</h3><ul><li><strong>t=0:</strong> \(A\) ist gerade in \(t\) (\(X\) gerade, \(A(t)=\operatorname{Re}X(it)\)), also \(A'(0)=0\); der Zielwert reduziert sich numerisch zu \(-A(0)A''(0)\). Die Referenz zeigt genau diesen Fall.</li><li><strong>Nullstellennähe:</strong> Bei \(t=14.134725141734695\) ist \(X(it)=\xi(\tfrac12+it)\) numerisch nahe \(0\) (\(A\approx-1{,}7\cdot10^{-18}\)); dann dominiert \(A'(t)^2\) den Zielwert. Die Ordinate ist nur ein fester numerischer Eingang und wird nicht als exakte Nullstelle verifiziert.</li><li><strong>Großes \(|t|\):</strong> Bei \(t=30\) sind \(A\), \(A'\), \(A''\), \(T\) und \(Q\) betragsmäßig klein (\(\approx10^{-15}\)); die Anzeige verwendet Exponentialdarstellung.</li><li><strong>u-Grenzfälle:</strong> große \(|u|\) zeigen den Trunkierungsfehler des Quotienten (\(O(u^2)\) nach der Ungeradheit), kleine \(|u|\) zeigen den wie \(1/|u|\) verstärkten Rundungsfehler der internen \(X'\)-Approximation. Kein numerischer Grenzübergang ersetzt <code>Tendsto</code>.</li><li><strong>Zweiseitigkeit:</strong> mathematisch gilt \(Q(u,t)=Q(-u,t)\) exakt (P ungerade); die beiden Vorzeichen werden im Labor unabhängig ausgewertet und unterscheiden sich numerisch nur um ihren Rundungsfehler. Die punktierte Umgebung wird beidseitig durchlaufen — der Satz gilt für \(u\to0\) mit \(u\neq0\).</li><li><strong>Gegenbeispiele:</strong> Es werden keine erfunden. Die isolierte <code>BrokenTarget</code>-Mutation ändert nur das Vorzeichen vor dem Term \(A\cdot A''\) in der <em>Konklusion</em> und wird strikt abgelehnt (Type mismatch, kein Olean). Das ist eine Negativkontrolle, kein Gegenbeispiel zum bewiesenen Theorem.</li></ul></div></div></section>

<section><h2>5. Formale Verifikation und tatsächliche Abhängigkeiten</h2><div class="panel"><table><tr><th>Prüfung</th><th>Ergebnis und Grenze</th></tr>
<tr><td>Frische Kompilierung</td><td>Zwei offizielle Target-Läufe; XiCenter, XiTransverse und XiPhase jeweils frisch mit Lean 4.35.0-rc4 und <code>warningAsError=true</code>. Alle sieben Textartefakte sind byte-identisch (Report-SHA <code>74671f0b…</code>).</td></tr>
<tr><td>Cache-Grenze</td><td>Die übrigen 20 Module der Import-Closure sind ein hash-gepinnter Abhängigkeitscache aus der Quittung <code>6c34e772…</code>, <strong>kein frisch durchgeführter Gesamt- oder Nanoda-Build</strong>.</td></tr>
<tr><td>Kernel und Axiome</td><td>trustLevel=0; 15 XiPhase-Konstanten exportiert und target-first sämtlich mit <code>#print axioms</code> geprüft. Ziel: genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; kein <code>sorryAx</code>. Pin-SHA <code>465da493…</code>.</td></tr>
<tr><td>Abhängigkeiten</td><td>44 typeDeps / 110 proofDeps. Required proofDeps umfassen <code>RHPhaseParity.laguerre_boundary</code>, <code>RHPhaseParity.P_axis</code>, <code>HasDerivAt.tendsto_slope_zero</code>, <code>RHPhaseParity.P</code>, <code>RHPhaseParity.A</code>, <code>zero_add</code>, <code>sub_zero</code>, <code>div_eq_inv_mul</code>.</td></tr>
<tr><td>Antizirkularität</td><td>Verboten und frisch abwesend: Selbstreferenz <code>laguerre_limit</code>, RH-Zielaussagen und <code>sorryAx</code>. <code>laguerre_limit</code> routet nachweislich durch den bereits formal verifizierten Vorgänger <code>laguerre_boundary</code>; umgekehrt steht <code>laguerre_limit</code> in keinen proofDeps/typeDeps von <code>laguerre_boundary</code>. <code>laguerre_limit</code> hat im Export keine Konsumenten und keine externen qualifizierten Referenzen.</td></tr>
<tr><td>Kontrollen</td><td>Zwei byte-identische Kontroll-Läufe (10 Artefakte, Report-SHA <code>2ce86932…</code>): tatsächliche Reapplication, <code>target_limit_unique</code> (Grenzwert = \(\operatorname{deriv}(u\mapsto P(u,t))\,0\)) und eine unabhängige Herleitung mit inline Produktregel plus <code>tendsto_slope_zero</code> ohne <code>laguerre_limit</code>, <code>laguerre_boundary</code> und <code>P_derivative</code>; strikte Ablehnung der Vorzeichenmutation in der Konklusion und von <code>sorry</code>; injiziertes Axiom erkannt und von der Whitelist verworfen.</td></tr>
<tr><td>History</td><td>Genau ein ändernder Commit <code>c4265056…</code> für XiPhase.lean in <code>--all</code>; Einführung und HEAD byte-identisch, Zielblock 94–98 byte-identisch (274 Bytes).</td></tr>
<tr><td>Review</td><td><strong>Ausstehend.</strong> Coordinator-Reproduktion, unabhängiger Read-only-Review und öffentliche Prüfung sind getrennte Evidenzstufen; bis zum Review wird kein Verdict behauptet.</td></tr></table>
<details><summary>Alle 44 typeDeps (maschinell exportiert)</summary><ul>%%TYPE_DEPS%%</ul></details>
<details><summary>Alle 110 proofDeps (maschinell exportiert)</summary><ul>%%PROOF_DEPS%%</ul></details></div></section>

<section><h2>6. Originalquelltext, Historie und wissenschaftliche Grenzen</h2><div class="panel"><button id="copy-proof" type="button">Zielblock kopieren</button> <span id="copy-status" class="small"></span>
<pre id="lean-proof">%%LEAN%%</pre>
<p><strong>Historie:</strong> Genau ein ändernder Commit <code>c42650568430f071d653cdee1f5eee939e126c3e</code>; Einführung und HEAD sind byte-identisch. Es gibt keine korrigierte oder widerlegte Frühfassung dieses Zielblocks. <a href="../data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722/history-verification.json">History-Nachweis</a>. Die preservierten nicht-offiziellen Läufe (Preliminary-01, Kontroll-Discovery) sind in der Evidence-Dokumentation gesondert ausgewiesen; fehlgeschlagene Versuche gab es nicht.</p>
<p><strong>Bewiesen:</strong> genau die genannte <code>Tendsto</code>-Aussage für alle reellen \(t\) unter den importierten Definitionen, <code>P_axis</code>, <code>laguerre_boundary</code> und <code>HasDerivAt.tendsto_slope_zero</code>. <strong>Nicht bewiesen:</strong> RH, das offene Vorzeichentor <code>rh_of_P_region</code>, ein Vorzeichen von \(A'^2-A\,A''\) (etwa eine Laguerre-Ungleichung für \(\xi\)), M1/T09, SSZ oder eine empirische physikalische Aussage. Numerische Übereinstimmung ist keine Verallgemeinerung und kein unabhängiger Naturgesetz-Nachweis.</p>
<p><strong>Weiterführend:</strong> <a href="xi-phase-laguerre-boundary.html">laguerre_boundary – individuelle Vorgängerseite</a>; <a href="xi-phase-p-derivative.html">P_derivative – individuelle Seite</a>; <a href="xi-phase-a-derivative.html">A_derivative</a>; <a href="xi-phase-a-second.html">A_second</a>; <a href="xi-phase-a.html">A – individuelle Definitionsseite</a>.</p></div></section>

<section lang="en" id="english"><h2>7. Complete English mathematical version</h2><div class="panel">
<h3>Statement and meaning</h3><p>For all real \(t\), with \(A(t)=\operatorname{Re}X(it)\) and \(P(x,t)=\operatorname{Re}(X'(x+it)\overline{X(x+it)})\), the theorem states <code>Tendsto (fun u =&gt; P u t / u) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv A t ^ 2 - A t * deriv (deriv A) t))</code>. In ordinary notation, the quotient \(Q(u,t)=P(u,t)/u\) converges two-sided (punctured at \(u=0\)) to \(T(t)=A'(t)^2-A(t)\,A''(t)\). Because \(P(0,t)=0\) (proven <code>P_axis</code>), \(P(u,t)/u\) is exactly the difference quotient \((P(u,t)-P(0,t))/(u-0)\) at \(0\), so the theorem identifies the limit of the difference quotient with the derivative supplied by <code>laguerre_boundary</code>. It is a limit/derivative identity, not a sign statement about \(A'^2-A\,A''\), not a zero localization and not a proof of RH.</p>
<h3>Exact elaborated type</h3><pre>%%ELAB%%</pre>
<h3>Complete derivation</h3><ol><li><strong>Predecessor derivative:</strong> <code>laguerre_boundary t</code> gives <code>HasDerivAt (fun u =&gt; P u t) T(t) 0</code> with \(T(t)=A'(t)^2-A(t)A''(t)\).</li><li><strong>Slope limit:</strong> <code>.tendsto_slope_zero</code> converts the derivative at \(0\) into the limit of the slope \((P(u,t)-P(0,t))/(u-0)\) on the punctured neighborhood \(\mathcal N[\neq]\,0\).</li><li><strong>Numerator collapse:</strong> <code>P_axis</code> (\(P\,0\,t=0\), proven via <code>P_horizontal</code> and even \(X\)) reduces \(P(u,t)-P(0,t)\) to \(P(u,t)\).</li><li><strong>Denominator collapse:</strong> <code>sub_zero</code> and <code>zero_add</code> reduce \(u-0\) to \(u\).</li><li><strong>Division form:</strong> <code>smul_eq_mul</code> and <code>div_eq_inv_mul</code> rewrite the slope's smul/inverse form into the plain division \(P(u,t)/u\) (honest precision: <code>smul_eq_mul</code> appears in the source simpa list but does not fire in the elaborated proof term — it is absent from the 110 proofDeps; the remaining lemmas achieve the normal form).</li><li><strong>Result, control and anti-circularity:</strong> the limit equals the predecessor's derivative value; the control <code>target_limit_unique</code> also identifies it with \(\operatorname{deriv}(u\mapsto P(u,t))\,0\). The fresh kernel export shows <code>laguerre_limit</code> routing through <code>laguerre_boundary</code> while <code>laguerre_boundary</code> does not reference <code>laguerre_limit</code> in its own dependencies — anti-circularity in both directions; no consumers of <code>laguerre_limit</code> in the export, no self-reference, no RH target, no <code>sorryAx</code>.</li></ol>
<h3>Interactive laboratory and edge cases</h3><p>The language-independent laboratory varies \(t\) and \(u\) (magnitude via \(\log_{10}|u|\), sign via a toggle), recomputes \(X\) and \(X'\) at \(s=\tfrac12+u+it\) by central differences with fixed internal step \(h=10^{-3}\), derives \(P(u,t)\), the quotient \(Q=P/u\), and at the axis point \(A,A',A''\) and the target \(T=A'^2-A\,A''\), and plots \(Q\) against \(\log_{10}|u|\) with the target line. Since \(P\) is odd in \(x\), \(Q(u,t)=Q(-u,t)\) holds mathematically exactly (the two signs are evaluated independently in the lab and differ only by their roundoff, ~\(10^{-10}\) at \(|u|=10^{-4}\)), and the residual scales like \(u^2\) (because \(P''(0)=0\)). The internal step \(h=10^{-3}\) was chosen empirically against the frozen 60-dps references (max axis error ≈ \(10^{-9}\), max quotient error ≈ \(1.1\cdot10^{-9}\) absolute over all 50 fixed \((t,u)\) points). Honest classification: \(h\) is a classical numerical differentiation step (truncation-versus-roundoff tradeoff), verified against independently computed analytic 60-dps references — not a model parameter adapted to explained observations; the formal proof chain and its verification do not depend on \(h\). The lab residual additionally contains the double-precision derivative roundoff amplified like \(1/|u|\) (≈ \(10^{-9}\) at \(|u|=10^{-4}\)), which dominates the true \(O(u^2)\) residual (≈ \(5\cdot10^{-12}\)) visible in the frozen references; below \(|u|\approx10^{-5}\) the display becomes roundoff-dominated. At \(t=0\), evenness of \(A\) gives \(A'(0)=0\) numerically. Near \(t=14.134725141734695\), \(X(it)\) is numerically close to zero and \(A'^2\) dominates; the ordinate is a fixed numerical input, not a verified exact zero. No counterexamples are invented; the sign-mutated BrokenTarget (sign before the \(A\cdot A''\) term in the conclusion) is only a rejected compiler control.</p>
<h3>Verification, provenance and limits</h3><p>Two official target runs freshly compile XiCenter, XiTransverse and XiPhase with warnings as errors and all seven text artifacts are byte-identical (report SHA <code>74671f0b…</code>). The other 20 modules are a hash-pinned dependency cache, not a fresh whole-repository or Nanoda rebuild. The trustLevel-0 export covers 15 constants; target-first axiom probes report only Classical.choice, Quot.sound and propext (pin SHA <code>465da493…</code>). There are 44 type dependencies and 110 proof dependencies. Two byte-identical control runs (10 artifacts, report SHA <code>2ce86932…</code>) verify actual reapplication, <code>target_limit_unique</code>, an independent derivation with an inlined product rule plus <code>tendsto_slope_zero</code> referencing neither laguerre_limit, laguerre_boundary nor P_derivative, strict rejection of sorry and of the sign mutation in the conclusion, and rejection of an injected axiom. The source file is bound to commit <code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code> with SHA-256 <code>504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6</code>; the target block lines 94–98 (274 bytes) has SHA-256 <code>8a8a4629dd673c94d3b30844f89e267f5a23bacc3ade9bea2b713ad09d413085</code>. Its only changing commit is <code>c42650568430f071d653cdee1f5eee939e126c3e</code>, byte-identical to HEAD. The independent review is <strong>pending</strong>; coordinator reproduction, independent read-only review and public verification are separate evidence levels.</p>
<p><strong>Scope:</strong> Zero fitting applies to the evidence chain: no model parameter was adapted to explained observations. The lab's internal differentiation step \(h\) is a numerical-analysis parameter (classical truncation/roundoff tradeoff, disclosed above, verified against independently computed analytic references); the formal theorem and its verification do not depend on it. Anti-circularity applies to the formal dependency chain. No RH, sign-gate, Laguerre-inequality, M1/T09, SSZ, physical or empirical closure is claimed. Numerical agreement is not a proof.</p></div></section>
'''

footer = r'''</main>
<footer class="footer"><div class="footer-inner"><div><strong>Segmented Spacetime Research Portal</strong><p>Static, provenance-first documentation generated from the public SSZ research corpus. No trackers, database, backend, or browser token.</p></div><div><strong>Research</strong><p><a href="../theory.html">Theory</a><br><a href="../tests.html">Tests</a><br><a href="../repositories.html">Repositories</a></p></div><div><strong>Integrity</strong><p><a href="../reproducibility.html">Reproducibility</a><br><a href="../SCIENTIFIC_SCOPE.md">Scientific scope</a><br><a href="../CONFLICT_REPORT.md">Conflict report</a></p></div></div></footer>
'''

script = r'''  const tInput=document.getElementById('t'),uInput=document.getElementById('logu'),signButton=document.getElementById('usign'),player=document.getElementById('proof-player');
  let manual=false,currentStep=0,uSign=1;const K=60,H=1e-3;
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
  function raw(x,t){
    const s=sAt(x,t),v=cxi(s),vp=cxi(c(s.re+H,s.im)),vm=cxi(c(s.re-H,s.im));
    const Xp=C.scale(C.sub(vp,vm),1/(2*H));
    const Xpp=C.scale(C.sub(C.add(vp,vm),C.scale(v,2)),1/(H*H));
    const P=C.mul(Xp,conj(v)).re;
    return {x,t,X:v,Xp,Xpp,P};
  }
  function axis(t){
    const e=raw(0,t),A=e.X.re,A1=-e.Xp.im,A2=-e.Xpp.re;
    const target=A1*A1-A*A2;
    const pform=C.mul(e.Xpp,conj(e.X)).re+(e.Xp.re*e.Xp.re+e.Xp.im*e.Xp.im);
    return {...e,A,A1,A2,target,pform,pformResidual:pform-target,axisIm:e.X.im,axisReXp:e.Xp.re,p0:e.P};
  }
  function evaluate(t,u){
    const a=axis(t),e=raw(u,t),Q=e.P/u;
    return {...a,u,P:e.P,quotient:Q,residual:Q-a.target};
  }
  function updateUPlot(t,currentU,current){
    const samples=[];for(let i=0;i<=20;i++){const lu=-5+i*0.25,au=Math.pow(10,lu),e=evaluate(t,au);samples.push({lu,au,Q:e.quotient});}
    const vals=samples.map(e=>e.Q).concat([current.target]);let lo=Math.min(...vals),hi=Math.max(...vals),pad=(hi-lo)*0.1||Math.max(1e-12,Math.abs(hi)*0.1);lo-=pad;hi+=pad;
    const X=lu=>70+(lu+5)/5*580,Y=v=>230-(v-lo)/(hi-lo)*190;
    document.getElementById('q-curve').setAttribute('d',samples.map((e,i)=>(i?'L':'M')+X(e.lu).toFixed(2)+' '+Y(e.Q).toFixed(2)).join(' '));
    const ty=Y(current.target);document.getElementById('target-line').setAttribute('y1',ty.toFixed(2));document.getElementById('target-line').setAttribute('y2',ty.toFixed(2));
    const lu=Math.log10(Math.abs(currentU)),markerX=X(lu);document.getElementById('u-marker').setAttribute('x1',markerX);document.getElementById('u-marker').setAttribute('x2',markerX);document.getElementById('u-point').setAttribute('cx',markerX);document.getElementById('u-point').setAttribute('cy',Y(current.quotient));document.getElementById('u-y-label').textContent='gelb: Q(|u|,t) (mathematisch =Q(-|u|,t), numerisch bis auf Rundung); cyan gestrichelt: Ziel T(t); Bereich '+fmt(lo)+' … '+fmt(hi);
  }
  function updateTable(t){
    const body=document.getElementById('u-rows');body.textContent='';[1,0.1,0.01,0.001,0.0001,-0.0001,-0.001,-0.01,-0.1,-1].forEach(u=>{const e=evaluate(t,u),tr=document.createElement('tr');[fmt(u),fmt(e.quotient),fmt(e.target),fmt(e.residual)].forEach(v=>{const td=document.createElement('td');td.textContent=v;tr.appendChild(td);});const td=document.createElement('td'),button=document.createElement('button');button.type='button';button.textContent='u wählen';button.dataset.u=String(u);button.onclick=()=>{uInput.value=String(Math.log10(Math.abs(u)));uSign=u<0?-1:1;signButton.textContent='Vorzeichen: '+(uSign>0?'+':'−');manual=true;update();};td.appendChild(button);tr.appendChild(td);body.appendChild(tr);});
  }
  const notes=['Vorgänger laguerre_boundary: HasDerivAt an der Achse mit Ziel T(t).','tendsto_slope_zero: Ableitung wird Steigungsgrenzwert auf N[≠]0.','P_axis: P 0 t = 0, Zähler kollabiert zu P(u,t).','sub_zero/zero_add: Nenner u-0 kollabiert zu u.','smul_eq_mul/div_eq_inv_mul: Steigungsform wird zu P(u,t)/u (smul_eq_mul feuert im elaborierten Term nicht).','Resultat = Ableitungswert des Vorgängers; Antizirkularität beide Richtungen.'];
  function update(){
    const t=Number(tInput.value),au=Math.pow(10,Number(uInput.value)),u=uSign*au;
    if(!Number.isFinite(t)||!Number.isFinite(u)||u===0){document.getElementById('calc').textContent='Ungültige Eingabe: t endlich, u endlich und ungleich 0.';return;}
    const e=evaluate(t,u);updateUPlot(t,u,e);updateTable(t);
    document.getElementById('calc').textContent='t='+String(Number(t.toPrecision(12)))+'\nu='+fmt(u)+'\nh='+fmt(H)+'\nA(t)='+fmt(e.A)+'\nA1(t)='+fmt(e.A1)+'\nA2(t)='+fmt(e.A2)+'\nA1^2='+fmt(e.A1*e.A1)+'\n-A*A2='+fmt(-e.A*e.A2)+'\nTarget='+fmt(e.target)+'\nP(u,t)='+fmt(e.P)+'\nQuotient='+fmt(e.quotient)+'\nResiduum='+fmt(e.residual)+'\nPDerivativeForm='+fmt(e.pform)+'\nPFormResiduum='+fmt(e.pformResidual)+'\nP0Axis='+fmt(e.p0)+'\nImXAxis='+fmt(e.axisIm)+'\nReXpAxis='+fmt(e.axisReXp);
    for(let i=0;i<6;i++)document.getElementById('step-panel-'+i).style.borderColor=i===currentStep?'#78dce8':'#31405e';document.getElementById('sync-note').textContent=notes[currentStep]+(manual?' Manuelle Parameter bleiben erhalten.':' Player-Preset aktiv.');
  }
  tInput.oninput=()=>{manual=true;update();};uInput.oninput=()=>{manual=true;update();};
  signButton.onclick=()=>{uSign=-uSign;signButton.textContent='Vorzeichen: '+(uSign>0?'+':'−');manual=true;update();};
  document.querySelectorAll('[data-t]').forEach(b=>b.onclick=()=>{tInput.value=b.dataset.t;manual=true;update();});
  player.addEventListener('proofstep',event=>{const detail=event.detail||{},requested=Number.isInteger(detail.index)?detail.index:0;currentStep=Math.max(0,Math.min(5,requested));if(!manual){const presets=[[0,-3],[1,-2],[-2.5,-3],[14.134725141734695,-4],[30,-3],[0,-4]];tInput.value=String(presets[currentStep][0]);uInput.value=String(presets[currentStep][1]);uSign=1;signButton.textContent='Vorzeichen: +';}update();});
  document.getElementById('copy-proof').onclick=async()=>{const status=document.getElementById('copy-status');try{await navigator.clipboard.writeText(document.getElementById('lean-proof').textContent);status.textContent='Kopiert.';}catch(e){status.textContent='Kopieren nicht verfügbar; bitte manuell auswählen.';}};
  update();
'''

page = prefix + body + footer + "<script>\n(function(){\n" + script + "\n})();\n</script></body></html>"

page = page.replace("%%ELAB%%", elab).replace("%%TYPE_DEPS%%", type_deps).replace("%%PROOF_DEPS%%", proof_deps).replace("%%REFERENCE_ROWS%%", reference_rows).replace("%%LEAN%%", lean)
out = ROOT / "proofs/xi-phase-laguerre-limit.html"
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
