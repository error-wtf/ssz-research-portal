#!/usr/bin/env python3
"""Build the individual bilingual RH.ChebyshevRamp.A_ramp research page.

Uses the shared native portal shell. The interactive Chebyshev ramp laboratory
evaluates von Mangoldt, psi_nat, A_ramp, the piecewise integral identity
A_ramp_eq_integral_psi, derivatives outside integer jump points, and R_cheb
directly in exact double precision in the browser, consuming only the frozen
60-dps numerical references for the static reference and jump-probe tables.
"""
from pathlib import Path
from decimal import Decimal
import hashlib
import html
import json
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
EV = ROOT / "data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722"
PIN = ROOT / "data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl"
record = json.loads(next(line for line in PIN.read_text(encoding="utf-8").splitlines() if line.startswith("{")))
source_record = json.loads((EV / "source-record.json").read_text(encoding="utf-8"))
summary = json.loads((EV / "evidence-summary.json").read_text(encoding="utf-8"))
assert record["name"] == "RH.ChebyshevRamp.A_ramp"
assert record["kind"] == "def" and not record["isPrivate"] and not record["isInternal"]
assert source_record["declaration"] == record["name"]
assert source_record["sourceSha256"] == "119d01d22fe7bae88f6e788cdb873b5c194920e16d17ed62266aa4e8c012825d"
assert source_record["record"]["elaboratedType"] == record["elaboratedType"]
assert source_record["record"]["typeDepCount"] == 1 and source_record["record"]["proofDepCount"] == 35
assert summary["ok"] is True

elab = html.escape(record["elaboratedType"])
type_deps = "\n".join(f"<li><code>{html.escape(x)}</code></li>" for x in record["typeDeps"])
proof_deps = "\n".join(f"<li><code>{html.escape(x)}</code></li>" for x in record["proofDeps"])
pin_sha = hashlib.sha256(PIN.read_bytes()).hexdigest()
source_record_hash = hashlib.sha256((EV / "source-record.json").read_bytes()).hexdigest()
run_sha8 = summary["officialTargetRuns"][0]["reproduction"]["sha256"][:8]
control_sha8 = summary["officialControlRuns"][0]["reproduction"]["sha256"][:8]
pin_sha8 = pin_sha[:8]


def fmt_sci(raw):
    if raw is None:
        return "—"
    d = Decimal(raw)
    if d == 0:
        return "0.0"
    return f"{d:.3e}"


def fmt_dec(raw):
    if raw is None:
        return "—"
    d = Decimal(raw)
    if d == 0:
        return "0.0"
    if abs(d) < Decimal("1e-4"):
        return f"{d:.4e}"
    return f"{d:.10f}"


reference_path = EV / "numerical-references.json"
references = json.loads(reference_path.read_text(encoding="utf-8"))
reference_script = ROOT / "scripts/reference_chebyshev_ramp_a_ramp.py"
assert references["unit"] == "a_ramp-6b7a7389f5"
assert references["mpmathDps"] == 60 and len(references["rows"]) == 19
assert references["fixedInputs"]["fitting"] is False
assert references["generatorSha256"] == hashlib.sha256(reference_script.read_bytes()).hexdigest()
reference_rows = "\n".join(
    f'<tr id="ref-row-{i}"><td><code>{html.escape(r["X"])}</code></td>'
    f'<td>{html.escape(r["displayPsi"])}</td>'
    f'<td>{html.escape(r["displayA"])}</td>'
    f'<td>{html.escape(r["displayDerivA"])}</td>'
    f'<td>{html.escape(r["displayR"])}</td>'
    f'<td><code>{html.escape(fmt_sci(r["integralResidual"]))}</code></td></tr>'
    for i, r in enumerate(references["rows"])
)
jump_rows = "\n".join(
    f'<tr id="jump-row-{i}"><td><code>{j["n"]}</code></td>'
    f'<td><code>{j["primeBase"] if j["primeBase"] is not None else "—"}</code></td>'
    f'<td>{html.escape(fmt_dec(j["aAtN"]))}</td>'
    f'<td>{html.escape(fmt_dec(j["continuityMaxDiff"]))}</td>'
    f'<td>{html.escape(fmt_dec(j["slopeJump"]))}</td>'
    f'<td><code>{html.escape(fmt_sci(j["slopeJumpResidual"]))}</code></td></tr>'
    for i, j in enumerate(references["jumpProbes"])
)
x_values_js = json.dumps(references["fixedInputs"]["xValues"])

source_path = ROOT.parent / "beweise-repo/forschung/riemann/prim-inversion/ChebyshevRamp.lean"
source_bytes = source_path.read_bytes()
target_lines_bytes = source_bytes.splitlines(keepends=True)[27:30]
target_sha = hashlib.sha256(b"".join(target_lines_bytes)).hexdigest()
target_byte_len = len(b"".join(target_lines_bytes))
source_lines = source_bytes.decode("utf-8").splitlines()
lean = html.escape("\n".join(source_lines[27:30]))
assert source_lines[27] == "def A_ramp (X : ℝ) : ℝ :="
assert source_lines[29] == "    ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / X)"

prefix = r'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico">
<title>RH.ChebyshevRamp.A_ramp – Geglättete Chebyshev-Rampe</title>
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
<nav class="breadcrumbs small" aria-label="Breadcrumb"><a href="../index.html">Overview</a><span>→</span><a href="../proofs.html">Proofs</a><span>→</span><a href="../proofs.html#domains">Riemann &amp; Zahlentheorie</a><span>→</span><a href="../proof-atlas.html">ChebyshevRamp.lean</a><span>→</span><span aria-current="page">RH.ChebyshevRamp.A_ramp</span></nav>
<header id="theorem-detail"><span class="badge">ÖFFENTLICHE DEFINITION · KERNEL-EXPORT · COORDINATOR-REPRODUKTION · KEIN RH-BEWEIS</span>
<h1><code>RH.ChebyshevRamp.A_ramp</code></h1>
<p class="muted">Individuelle Definitionsseite · beweise@<code>0bf3722</code> · ChebyshevRamp.lean:28–30<br>Quell-SHA-256 (gesamte Datei): <code>119d01d22fe7bae88f6e788cdb873b5c194920e16d17ed62266aa4e8c012825d</code> · Zielblock 28–30 (%%TARGET_BYTES%% Bytes): <code>%%TARGET_SHA%%</code><br>Deklarations-ID: <code>a_ramp-6b7a7389f5</code> · Kernel-Name exakt und öffentlich</p>
<p><a href="https://github.com/error-wtf/beweise/blob/0bf3722a4e9bb07344f3b615fa00cf148182b36c/forschung/riemann/prim-inversion/ChebyshevRamp.lean#L28-L30">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl">Kernel-Export</a> · <a href="../data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/evidence-summary.json">Evidence-Summary</a> · <a href="../data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/source-record.json">Source-Record</a> · <a href="../data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/numerical-references.json">Numerik-Referenzen</a> · Unabhängiger Review: <strong>ausstehend</strong> (Coordinator-Reproduktion ist davon getrennt auszuweisen)</p></header>

'''

body = r'''<section class="panel" id="statement-panel"><h2>1. Frage, exakte Definition und mathematische Idee</h2>
<p><strong>Welche Frage beantwortet diese Definition?</strong> Die klassische Chebyshev-Funktion \(\psi(x)=\sum_{1\le n\le\lfloor x\rfloor}\Lambda(n)\) (mit der von-Mangoldt-Funktion \(\Lambda(n)=\ln p\) für \(n=p^k\), sonst \(0\)) ist eine Sprungfunktion. <code>RH.ChebyshevRamp.A_ramp</code> definiert eine <em>geglättete</em>, stetige Rampenversion \(A(X)\), bei der jede Primzahlpotenz erst mit Gewicht \(\frac{1}{n}-\frac{1}{X}\) ab der Stelle \(X=n\) linear in \(1/X\) anläuft.</p>
<p><strong>Warum relevant?</strong> Weil der Faktor \(\frac{1}{n}-\frac{1}{X}\) genau bei \(X=n\) verschwindet, erzeugt das Zuschalten eines neuen Summanden keinen Sprung, sondern nur einen Knick der Steigung um \(\Lambda(n)/n^2\). Im selben Modul beweist Lean exakt \(A(X)=\int_1^X \psi(t)/t^2\,dt\) für \(X\ge 1\) (<code>A_ramp_eq_integral_psi</code>) und \(A'(X)=\psi(X)/X^2\) für nicht-ganzzahlige \(X&gt;1\) (<code>hasDerivAt_A_ramp_of_not_nat</code>). Diese Seite dokumentiert ausschließlich die <strong>Definition</strong> <code>A_ramp</code> — keinen Beweis des Primzahlsatzes, keine Mertens-Schätzung und <strong>keinen</strong> RH-Beweis.</p>
<div class="formula">\[A_{\mathrm{ramp}}(X) := \sum_{n=1}^{\lfloor X\rfloor} \Lambda(n)\,\left(\frac{1}{n} - \frac{1}{X}\right) \qquad (X \in \mathbb R).\]</div>
<details><summary>Exakter elaborierter Lean-Kernel-Typ</summary><pre>%%ELAB%%</pre></details>
<p><strong>Beziehung zu den Nachbardeklarationen im selben Modul:</strong> <code>psi_nat</code> liefert die Sprungfunktion \(\psi(x)\); <code>R_cheb c₀ X := A_ramp X - Real.log X - c₀</code> definiert den zentrierten Primzahlrest (der Docstring nennt den heuristischen Konstantenwert \(c_0=-(1+\gamma_E)\), ohne einen Grenzwertsatz in Lean zu formalisieren). Alle Sätze über <code>A_ramp</code> (Integraldarstellung und Ableitung außerhalb \(\mathbb N\)) sind reine Konsumenten dieser Definition — keiner fließt in <code>A_ramp</code> zurück.</p></section>

<section id="visualization"><h2>2. Individuelles interaktives Chebyshev-Rampen-Labor</h2><div class="panel" id="lab-panel">
<p>Verändere <strong>X</strong> (Bereich \(0{,}5\) bis \(500\)) per Schieberegler, Preset-Taste oder über die fixe Referenztabelle. Der Browser berechnet direkt in IEEE-754-Doppelpräzision \(\Lambda(n)\) (Primzahlpotenz-Faktorisierung), \(\psi(X)\), \(A_{\mathrm{ramp}}(X)\), das stückweise Integral \(\int_1^X \psi(t)/t^2\,dt\), die Ableitung \(A'(X)=\psi(X)/X^2\) (nur für nicht-ganzzahlige \(X&gt;1\)), sowie \(R_{\mathrm{cheb}}(c_0,X)=A(X)-\ln X-c_0\) mit \(c_0=-(1+\gamma_E)\). Der erste Plot vergleicht \(A_{\mathrm{ramp}}(X)\) (gold) mit \(\ln X+c_0\) (blau/cyan gestrichelt); der zweite Plot zeigt den zentrierten Rest \(R_{\mathrm{cheb}}(c_0,X)\) (grün) um die Nulllinie. Alle Browserwerte sind numerische Illustrationen, <strong>kein Beweis</strong>.</p>
<div class="controls"><label>X <input id="x-slider" type="range" min="0.5" max="500" step="0.1" value="30"></label></div>
<div class="controls"><button type="button" data-x="1">X=1</button><button type="button" data-x="2">X=2</button><button type="button" data-x="3">X=3</button><button type="button" data-x="10">X=10</button><button type="button" data-x="30">X=30</button><button type="button" data-x="50">X=50</button><button type="button" data-x="100">X=100</button></div>
<svg id="a-plot" class="plot" viewBox="0 0 720 260" role="img" aria-label="A_ramp(X) im Vergleich zu log(X) plus c0">
<rect class="plot-background" x="35" y="18" width="650" height="210" fill="var(--proof-plot-bg)" stroke="var(--proof-plot-border)"/>
<line x1="70" y1="205" x2="660" y2="205" stroke="var(--proof-plot-axis)"/><line x1="70" y1="36" x2="70" y2="205" stroke="var(--proof-plot-axis)"/>
<text x="42" y="31" fill="var(--proof-plot-text)" font-size="11" id="a-plot-label">Gold: A_ramp(X) · gestrichelt: ln(X) + c₀</text>
<text x="642" y="220" fill="var(--proof-plot-text)" font-size="11">X</text>
<path id="log-curve" fill="none" stroke="var(--proof-plot-accent)" stroke-width="2" stroke-dasharray="6 4"/>
<path id="a-curve" fill="none" stroke="var(--proof-plot-gold)" stroke-width="2.2"/>
<line id="x-marker-a" x1="70" y1="36" x2="70" y2="205" stroke="var(--proof-plot-bad)" stroke-dasharray="3 3"/>
<circle id="a-point" cx="70" cy="205" r="5" fill="var(--proof-plot-good)"/></svg>
<svg id="r-plot" class="plot" viewBox="0 0 720 210" role="img" aria-label="Zentrierter Rest R_cheb(c0, X) um Null">
<rect class="plot-background" x="35" y="18" width="650" height="162" fill="var(--proof-plot-bg)" stroke="var(--proof-plot-border)"/>
<line id="r-zero-line" x1="70" y1="100" x2="660" y2="100" stroke="var(--proof-plot-axis)" stroke-dasharray="4 3"/>
<line x1="70" y1="36" x2="70" y2="162" stroke="var(--proof-plot-axis)"/>
<text x="42" y="31" fill="var(--proof-plot-text)" font-size="11" id="r-plot-label">Grün: R_cheb(c₀, X) = A_ramp(X) − ln(X) − c₀ (mit c₀ = −(1 + γ_E))</text>
<path id="r-curve" fill="none" stroke="var(--proof-plot-good)" stroke-width="2"/>
<line id="x-marker-r" x1="70" y1="36" x2="70" y2="162" stroke="var(--proof-plot-bad)" stroke-dasharray="3 3"/>
<circle id="r-point" cx="70" cy="100" r="5" fill="var(--proof-plot-gold)"/></svg>
<pre id="calc" class="viz-output" aria-live="polite"></pre>
<div class="table-wrap"><table><thead><tr><th>X (fixiert)</th><th>⌊X⌋</th><th>A_ramp(X)</th><th>R_cheb(c₀,X)</th><th>Auswahl</th></tr></thead><tbody id="x-rows"></tbody></table></div>
<p class="small muted">Hinweis: Die Konstante \(c_0=-(1+\gamma_E)\) (Euler–Mascheroni \(\gamma_E\approx 0{,}5772156649\)) wird nur zur Illustration von <code>R_cheb</code> aus dem Quell-Docstring übernommen; im Lean-Modul wird weder \(R_{\mathrm{cheb}}(c_0,X)\to 0\) noch eine Schranke \(O(\cdot)\) bewiesen. Für ganzzahlige Stellen \(X\in\mathbb N\) (potenzielle Sprungstellen von \(\psi\)) und \(X\le 1\) wird \(A'(X)\) bewusst nicht als Ableitung ausgewiesen (Rand der Hypothese in <code>hasDerivAt_A_ramp_of_not_nat</code>). Die Plots decken den Bereich \([1, x_{\max}]\) ab; für \(X&lt;1\) werden die Positionsmarker ausgeblendet.</p></div></section>

<section id="proof-player" class="proof-player" tabindex="0"><h2>3. Individueller mathematischer Proof Player</h2><div class="panel">
<p class="small muted">Sechs autorierte Schritte zur Definition <code>A_ramp</code> und ihrer belegten Einbettung in <code>ChebyshevRamp.lean</code> (keine erfundenen InfoTree-Zwischenziele). Manuelle Laborparameter bleiben geschützt.</p>
<div class="controls"><button id="prev" type="button">◀</button><button id="next" type="button">▶</button><button id="play" type="button">Automatisch ▶</button><button id="reset" type="button">↺</button><button id="fullscreen" type="button">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="5" value="0" aria-label="Schritt auswählen">
<article class="step active" id="step-panel-0"><h3>1. Exakte Definition <code>RH.ChebyshevRamp.A_ramp</code></h3><p>Summiert wird über \(n\in\{1,\dots,\lfloor X\rfloor\}\); für \(X&lt;1\) ist <code>Nat.floor X = 0</code> und die Summe über <code>Finset.Icc 1 0</code> leer (\(0\)).</p><pre>def A_ramp (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor X),
    ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / X)</pre></article>
<article class="step" id="step-panel-1"><h3>2. Randfall \(X\le 1\) und erster Sprungpunkt \(X=2\)</h3><p>Für \(X=1\) gilt \(\Lambda(1)=0\). Bei \(X=2\) tritt zwar \(\Lambda(2)=\ln 2&gt;0\) in die Summe ein, aber der Rampenfaktor \(\frac{1}{2}-\frac{1}{2}=0\) tilgt den Beitrag — die Kontrolle <code>target_at_two_eq_zero</code> beweist \(A_{\mathrm{ramp}}(2)=0\).</p><pre>theorem target_at_two_eq_zero :
    RH.ChebyshevRamp.A_ramp 2 = 0</pre></article>
<article class="step" id="step-panel-2"><h3>3. Erster nichttrivialer Wert \(X=3\) und Nichtnegativität</h3><p>Bei \(X=3\) gilt \(\Lambda(1)=0\), \(\frac{1}{3}-\frac{1}{3}=0\), und es bleibt genau \(\Lambda(2)\cdot(\frac{1}{2}-\frac{1}{3})=\frac{\ln 2}{6}\). Für jedes \(X&gt;0\) und \(1\le n\le\lfloor X\rfloor\) sind beide Faktoren \(\ge 0\) (<code>target_nonneg</code>).</p><pre>theorem target_at_three :
    RH.ChebyshevRamp.A_ramp 3 = Real.log 2 / 6</pre></article>
<article class="step" id="step-panel-3"><h3>4. Integraldarstellung <code>A_ramp_eq_integral_psi</code></h3><p>Schreibt man \(\frac{1}{n}-\frac{1}{X}=\int_1^X \mathbf{1}_{[n,\infty)}(t)\,t^{-2}\,dt\) und tauscht endliche Summe mit Integral, ergibt sich für alle \(X\ge 1\) exakt \(A_{\mathrm{ramp}}(X)=\int_1^X \psi(t)/t^2\,dt\). Die unabhängige Kontrolle rekonstruiert dieselbe Identität ohne Import von <code>ChebyshevRamp</code>.</p><pre>theorem A_ramp_eq_integral_psi {X : ℝ} (hX : 1 ≤ X) :
    A_ramp X = ∫ t in (1 : ℝ)..X, psi_nat t / t ^ 2</pre></article>
<article class="step" id="step-panel-4"><h3>5. Ableitung außerhalb der Sprungstellen</h3><p>Für \(X&gt;1\) mit \(X\notin\mathbb N\) ist \(\lfloor y\rfloor\) auf einer offenen Kugel um \(X\) konstant; gliedweises Differenzieren von \(\frac{1}{n}-\frac{1}{y}\) liefert \(A'(X)=\psi(X)/X^2\) (<code>hasDerivAt_A_ramp_of_not_nat</code>). An Primzahlpotenzen \(n=p^k\) springt die Steigung um \(\Lambda(n)/n^2\).</p><pre>theorem hasDerivAt_A_ramp_of_not_nat {X : ℝ} (hX : 1 &lt; X)
    (hnot : ∀ n : ℕ, X ≠ n) :
    HasDerivAt A_ramp (psi_nat X / X ^ 2) X</pre></article>
<article class="step" id="step-panel-5"><h3>6. <code>R_cheb</code>, Antizirkularität und Konsumenten</h3><p>Die Definition <code>A_ramp</code> referenziert ausschließlich Mathlib/Std-Konstanten (1 <code>typeDep</code>, 35 <code>proofDeps</code>), weder sich selbst noch <code>R_cheb</code>, keines der Modultheoreme und kein <code>sorryAx</code>. Im selben Modul konsumieren genau vier Deklarationen die Definition (<code>A_ramp_eq_integral_psi</code>, <code>R_cheb</code>, <code>hasDerivAt_A_ramp_of_not_nat</code>, <code>hasDerivAt_R_cheb_of_not_nat</code>); außerhalb von <code>ChebyshevRamp.lean</code> gibt es im Repo 0 externe Lean-Konsumenten.</p><pre>def R_cheb (c₀ X : ℝ) : ℝ :=
  A_ramp X - Real.log X - c₀</pre></article>
<p id="sync-note" class="small muted" aria-live="polite"></p></div></section>

<section><h2>4. Beispiele, Sprungstellen und Gegenproben</h2><div class="grid">
<div class="panel"><h3>Versionierte Coordinator-mpmath-Referenz (60 Dezimalstellen)</h3>
<div class="table-wrap"><table><thead><tr><th>X</th><th>ψ(X)</th><th>A_ramp(X)</th><th>A′(X)</th><th>R_cheb(c₀,X)</th><th>∫-Residuum</th></tr></thead><tbody>%%REFERENCE_ROWS%%</tbody></table></div>
<p class="small">Quelle: <a href="../data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/numerical-references.json">numerical-references.json</a> (<a href="../scripts/reference_chebyshev_ramp_a_ramp.py">Generator</a>, 60 dps, <code>fitting=false</code>). Das maximale Integralresiduum über alle 18 festen Punkte mit \(X\ge 1\) beträgt ca. \(3{,}7\cdot 10^{-60}\) (reine Rundung; bei \(X=0{,}5\) ist das Integral nicht aufgeführt). Numerische Illustration, kein Beweis.</p></div>
<div class="panel"><h3>Stetigkeit und Steigungsknick an Sprungstellen (\(n\pm 10^{-4}\))</h3>
<div class="table-wrap"><table><thead><tr><th>n</th><th>Basis p</th><th>A_ramp(n)</th><th>max|ΔA|</th><th>Λ(n)/n²</th><th>Knick-Res.</th></tr></thead><tbody>%%JUMP_ROWS%%</tbody></table></div>
<ul><li><strong>Exakte Werte (Lean-Kontrollen):</strong> \(A(X)=0\) für \(X\le 1\), \(A(2)=0\), \(A(3)=\frac{\ln 2}{6}\).</li><li><strong>Gegenbeispiel/Negativkontrolle:</strong> Die isolierte <code>BrokenTarget</code>-Mutation dreht genau das Minuszeichen in <code>A_ramp</code> zu einem Plus (\(1/n+1/X\)) und wird strikt abgelehnt (<code>change</code>-Taktikfehler und ungelöste Ziele, kein Olean). Das ist eine Compiler-Negativkontrolle, kein Gegenbeispiel zur Definition.</li></ul></div></div></section>

<section><h2>5. Formale Verifikation und tatsächliche Abhängigkeiten</h2><div class="panel"><div class="table-wrap"><table><tr><th>Prüfung</th><th>Ergebnis und Grenze</th></tr>
<tr><td>Frische Kompilierung</td><td><code>ChebyshevRamp.lean</code> importiert <strong>nur Mathlib</strong> (0 Projektimporte). Zwei offizielle Target-Läufe kompilieren 100 % frisch mit Lean 4.35.0-rc4 und <code>warningAsError=true</code>; alle Textartefakte byte-identisch (Report-SHA <code>%%RUN_SHA8%%…</code>); erzeugtes Olean (<code>109157ad…</code>) stimmt byte-identisch mit dem Eintrag in Quittung <code>6c34e772…</code> überein (kein Projekt-Cache auf <code>LEAN_PATH</code>, kein neuer Nanoda-Replay).</td></tr>
<tr><td>Kernel und Axiome</td><td>trustLevel=0; alle 17 Konstanten von <code>ChebyshevRamp</code> exportiert und vollständig geprüft (15 öffentliche/simp-Namen via <code>#print axioms</code> target-first plus 2 private Lemmata via <code>Lean.collectAxioms</code> wegen numerischem Namensbestandteil <code>0</code>). Ziel: genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; kein <code>sorryAx</code>. Pin-SHA <code>%%PIN_SHA8%%…</code>.</td></tr>
<tr><td>Abhängigkeiten</td><td>1 <code>typeDep</code> (<code>Real</code>) / 35 <code>proofDeps</code> (u. a. <code>Finset.sum</code>, <code>Finset.Icc</code>, <code>Nat.floor</code>, <code>ArithmeticFunction.vonMangoldt</code>, <code>HMul.hMul</code>, <code>HSub.hSub</code>, <code>HDiv.hDiv</code>).</td></tr>
<tr><td>Antizirkularität &amp; Konsumenten</td><td>Abwesend: Selbstreferenz <code>RH.ChebyshevRamp.A_ramp</code>, <code>R_cheb</code>, alle drei Modultheoreme, <code>RiemannHypothesis</code> und <code>sorryAx</code>. In-Modul-Konsumenten: <code>A_ramp_eq_integral_psi</code>, <code>R_cheb</code>, <code>hasDerivAt_A_ramp_of_not_nat</code>, <code>hasDerivAt_R_cheb_of_not_nat</code>; 0 externe Lean-Konsumenten im gesamten Repo.</td></tr>
<tr><td>Kontrollen</td><td>Zwei byte-identische Kontroll-Läufe (Report-SHA <code>%%CONTROL_SHA8%%…</code>): 4 Konstruktionschecks gegen das Ziel (<code>target_eq_zero_of_le_one</code>, <code>target_at_two_eq_zero</code>, <code>target_at_three</code>, <code>target_nonneg</code>), eine isolierte <code>IndependentChain</code> (nur Mathlib, ohne <code>ChebyshevRamp</code>) inklusive eigenständigem Integralbeweis, strikte Ablehnung von <code>sorry</code> und der Vorzeichenmutation in <code>A_ramp</code>, sowie Whitelist-Ablehnung eines injizierten Axioms <code>chebyshevRampArchiveContamination</code>.</td></tr>
<tr><td>History</td><td>Genau ein ändernder Commit <code>cf0e4ba2…</code> für <code>ChebyshevRamp.lean</code> in <code>--all</code>; Einführung und HEAD byte-identisch, Zielblock 28–30 byte-identisch.</td></tr>
<tr><td>Review</td><td><strong>Ausstehend.</strong> Coordinator-Reproduktion, unabhängiger Read-only-Review und öffentliche Prüfung sind getrennte Evidenzstufen; bis zum Review wird kein Verdict behauptet.</td></tr></table></div>
<details><summary>Alle 1 typeDep (maschinell exportiert)</summary><ul>%%TYPE_DEPS%%</ul></details>
<details><summary>Alle 35 proofDeps (maschinell exportiert)</summary><ul>%%PROOF_DEPS%%</ul></details></div></section>

<section><h2>6. Originalquelltext, Historie und wissenschaftliche Grenzen</h2><div class="panel"><button id="copy-proof" type="button">Zielblock kopieren</button> <span id="copy-status" class="small"></span>
<pre id="lean-proof">%%LEAN%%</pre>
<p><strong>Historie:</strong> Genau ein ändernder Commit <code>cf0e4ba2155ecba87c202ce655167871d6298f5a</code>; Einführung und HEAD sind byte-identisch. <a href="../data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/history-verification.json">History-Nachweis</a>. Frühere, nicht-offizielle Vorläufe (Preliminary-01 wegen <code>#print axioms</code>-Syntax auf privaten Namen, Discovery-01 bis -04) sind ehrlich preserviert und dokumentiert.</p>
<p><strong>Bewiesen/definiert:</strong> die exakte reelle Funktion <code>A_ramp</code> und in den Kontrollen ihre Spezialwerte/Nichtnegativität; im selben Lean-Modul zusätzlich Integraldarstellung und Ableitung außerhalb \(\mathbb N\). <strong>Nicht bewiesen:</strong> Primzahlsatz (PNT), Mertens-Schätzung, Asymptotik \(R_{\mathrm{cheb}}(c_0,X)\to 0\), RH, M1/T09, SSZ oder empirische Aussagen. Numerische Werte sind Illustrationen, kein Beweis.</p></div></section>

<section lang="en" id="english"><h2>7. Complete English mathematical version</h2><div class="panel">
<h3>Definition and meaning</h3><p>For any real \(X\), <code>RH.ChebyshevRamp.A_ramp</code> defines the smoothed Chebyshev ramp \(A_{\mathrm{ramp}}(X)=\sum_{1\le n\le\lfloor X\rfloor}\Lambda(n)\bigl(\frac{1}{n}-\frac{1}{X}\bigr)\), where \(\Lambda\) is the von Mangoldt function. Unlike the step function \(\psi(x)=\sum_{1\le n\le\lfloor x\rfloor}\Lambda(n)\), each new prime-power term enters with factor \(\frac{1}{n}-\frac{1}{X}\), which vanishes at \(X=n\). Hence \(A_{\mathrm{ramp}}\) is continuous at integers while exhibiting a slope jump of \(\Lambda(n)/n^2\) at prime powers. Within the same module, Lean proves the integral identity \(A_{\mathrm{ramp}}(X)=\int_1^X \psi(t)/t^2\,dt\) for \(X\ge 1\) (<code>A_ramp_eq_integral_psi</code>) and the derivative \(A'_{\mathrm{ramp}}(X)=\psi(X)/X^2\) for non-integer \(X&gt;1\) (<code>hasDerivAt_A_ramp_of_not_nat</code>). This page documents the definition itself — not a proof of PNT, Mertens' estimate, or RH.</p>
<h3>Exact elaborated type</h3><pre>%%ELAB%%</pre>
<h3>Complete derivation and module context</h3><ol><li><strong>Definition:</strong> finite sum over <code>Finset.Icc 1 (Nat.floor X)</code>; for \(X&lt;1\) the sum is empty and equals \(0\).</li><li><strong>Boundary and first jump:</strong> \(\Lambda(1)=0\) gives \(A(1)=0\); at \(X=2\), \(\frac{1}{2}-\frac{1}{2}=0\) cancels \(\Lambda(2)=\ln 2\), so \(A(2)=0\).</li><li><strong>First nonzero closed form and sign:</strong> \(A(3)=\frac{\ln 2}{6}\), and for all \(X&gt;0\) every summand is nonnegative.</li><li><strong>Integral identity:</strong> rewriting \(\frac{1}{n}-\frac{1}{X}=\int_1^X \mathbf{1}_{[n,\infty)}(t)\,t^{-2}\,dt\) yields \(A(X)=\int_1^X \psi(t)/t^2\,dt\) for \(X\ge 1\); the isolated control module re-proves this independently from Mathlib alone.</li><li><strong>Derivative off integers:</strong> for \(X&gt;1\), \(X\notin\mathbb N\), the floor is locally constant, yielding \(A'(X)=\psi(X)/X^2\).</li><li><strong>Centered remainder, consumers and anti-circularity:</strong> <code>A_ramp</code> references only Mathlib/Std constants (1 typeDep, 35 proofDeps) and zero module theorems or self-references. Exactly four in-module declarations consume <code>A_ramp</code> (<code>A_ramp_eq_integral_psi</code>, <code>R_cheb</code>, <code>hasDerivAt_A_ramp_of_not_nat</code>, <code>hasDerivAt_R_cheb_of_not_nat</code>), with 0 external Lean consumers across the repository.</li></ol>
<h3>Interactive laboratory and edge cases</h3><p>The browser laboratory evaluates \(\Lambda(n)\), \(\psi(X)\), \(A_{\mathrm{ramp}}(X)\), the piecewise integral \(\int_1^X\psi(t)/t^2\,dt\), derivatives off integers, and \(R_{\mathrm{cheb}}(c_0,X)\) using \(c_0=-(1+\gamma_E)\) (cited from the docstring only; no asymptotic limit for \(R_{\mathrm{cheb}}\) is formalized in Lean). The two plots cover \([1, x_{\max}]\), comparing \(A_{\mathrm{ramp}}(X)\) with \(\ln X+c_0\) and displaying the centered remainder around \(0\); for \(X&lt;1\), position markers are hidden. All values are numerical illustrations, not proofs. Derivatives are intentionally withheld at integer points (potential jumps of \(\psi\)) and for \(X\le 1\).</p>
<h3>Verification, provenance and limits</h3><p><code>ChebyshevRamp.lean</code> imports only Mathlib (zero project imports) and compiles 100% freshly with Lean 4.35.0-rc4 and warnings as errors in two byte-identical official runs (report SHA <code>%%RUN_SHA8%%…</code>), producing an olean (<code>109157ad…</code>) byte-identical to the entry in the historical receipt <code>6c34e772…</code> (no new Nanoda replay is executed). All 17 kernel constants are exported with trustLevel 0 and axiom-audited (15 via <code>#print axioms</code> target-first plus 2 private lemmas via <code>Lean.collectAxioms</code>); target axioms are exactly Classical.choice, Quot.sound, propext (pin SHA <code>%%PIN_SHA8%%…</code>). Two byte-identical control runs (report SHA <code>%%CONTROL_SHA8%%…</code>) prove four algebraic checks on the target, an isolated independent chain with its own integral proof, strict rejection of <code>sorry</code> and of the single sign flip (\(1/n-1/X\to 1/n+1/X\)), and whitelist rejection of an injected axiom. Source commit: <code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code>; file SHA-256: <code>119d01d22fe7bae88f6e788cdb873b5c194920e16d17ed62266aa4e8c012825d</code>; sole changing commit: <code>cf0e4ba2155ecba87c202ce655167871d6298f5a</code>. Independent review is <strong>pending</strong>. No PNT, Mertens, RH, M1/T09, or SSZ closure is claimed.</p></div></section>
'''

footer = r'''</main>
<footer class="footer"><div class="footer-inner"><div><strong>Segmented Spacetime Research Portal</strong><p>Static, provenance-first documentation generated from the public SSZ research corpus. No trackers, database, backend, or browser token.</p></div><div><strong>Research</strong><p><a href="../theory.html">Theory</a><br><a href="../tests.html">Tests</a><br><a href="../repositories.html">Repositories</a></p></div><div><strong>Integrity</strong><p><a href="../reproducibility.html">Reproducibility</a><br><a href="../SCIENTIFIC_SCOPE.md">Scientific scope</a><br><a href="../CONFLICT_REPORT.md">Conflict report</a></p></div></div></footer>
'''

script = r'''  const xSlider=document.getElementById('x-slider'),player=document.getElementById('proof-player');
  const X_FIXED=%%X_VALUES_JS%%;
  const GAMMA=0.57721566490153286060651209;
  const C0=-(1+GAMMA);
  let manual=false,currentStep=0;
  function primePowerBase(n){if(n<2)return null;for(let d=2;d*d<=n;d++){if(n%d===0){let m=n;while(m%d===0)m/=d;return m===1?d:null;}}return n;}
  const MAX_N=500;const LAM=new Float64Array(MAX_N+1);const PSI=new Float64Array(MAX_N+1);const HARM=new Float64Array(MAX_N+1);
  for(let n=1;n<=MAX_N;n++){const p=primePowerBase(n);LAM[n]=p===null?0:Math.log(p);PSI[n]=PSI[n-1]+LAM[n];HARM[n]=HARM[n-1]+LAM[n]/n;}
  function evalAt(x){
    const fl=x>=1?Math.floor(x):0;
    const isInt=Math.abs(x-Math.round(x))<1e-12;
    const psi=PSI[fl];
    const harm=HARM[fl];
    const aRamp=fl>=1?(harm-psi/x):0;
    let intPsi=null;
    if(x>=1){
      let tot=0;
      for(let k=1;k<=fl;k++){
        const hi=Math.min(k+1,x);
        if(hi>k)tot+=PSI[k]*(1/k-1/hi);
      }
      intPsi=tot;
    }
    const derivA=(x>1&&!isInt)?psi/(x*x):null;
    const rCheb=x>0?(aRamp-Math.log(x)-C0):null;
    const derivR=(x>1&&!isInt)?(psi-x)/(x*x):null;
    return {x,fl,isInt,psi,harm,aRamp,intPsi,intRes:intPsi===null?null:(aRamp-intPsi),derivA,rCheb,derivR,psiOverX:x>0?psi/x:null};
  }
  function fmt(v){if(v===null||v===undefined)return '— (ganzzahlige Stelle/Rand)';if(!isFinite(v))return String(v);if(v!==0&&Math.abs(v)<1e-4||Math.abs(v)>=1e5)return v.toExponential(10);return v.toFixed(12);}
  function buildTable(){
    const tbody=document.getElementById('x-rows');tbody.textContent='';
    X_FIXED.forEach(xs=>{
      const x=Number(xs),e=evalAt(x),tr=document.createElement('tr');
      [xs,String(e.fl),fmt(e.aRamp),fmt(e.rCheb)].forEach(val=>{const td=document.createElement('td');td.textContent=val;tr.appendChild(td);});
      const td=document.createElement('td'),btn=document.createElement('button');
      btn.type='button';btn.textContent='X wählen';btn.dataset.x=xs;
      btn.onclick=()=>{xSlider.value=xs;manual=true;update(Number(xs));};
      td.appendChild(btn);tr.appendChild(td);tbody.appendChild(tr);
    });
  }
  function updatePlots(cur){
    const xMax=Math.max(30,Math.min(MAX_N,Math.ceil(cur.x*1.15)));
    const samples=[];const steps=120;
    for(let i=0;i<=steps;i++){const x=1+(xMax-1)*i/steps;const e=evalAt(x);samples.push({x,a:e.aRamp,lg:Math.log(x)+C0,r:e.rCheb});}
    const aVals=samples.flatMap(s=>[s.a,s.lg]);let aLo=Math.min(...aVals),aHi=Math.max(...aVals);const aPad=(aHi-aLo)*0.08||0.5;aLo-=aPad;aHi+=aPad;
    const Xpx=x=>70+(Math.max(1,Math.min(xMax,x))-1)/(xMax-1)*590;
    const Ya=v=>205-(v-aLo)/(aHi-aLo)*169;
    document.getElementById('a-curve').setAttribute('d',samples.map((s,i)=>(i?'L':'M')+Xpx(s.x).toFixed(2)+' '+Ya(s.a).toFixed(2)).join(' '));
    document.getElementById('log-curve').setAttribute('d',samples.map((s,i)=>(i?'L':'M')+Xpx(s.x).toFixed(2)+' '+Ya(s.lg).toFixed(2)).join(' '));
    const inPlot=cur.x>=1;
    const vis=inPlot?'visible':'hidden';
    const mx=Xpx(cur.x);
    document.getElementById('x-marker-a').setAttribute('visibility',vis);
    document.getElementById('a-point').setAttribute('visibility',vis);
    document.getElementById('x-marker-r').setAttribute('visibility',vis);
    document.getElementById('r-point').setAttribute('visibility',vis);
    document.getElementById('x-marker-a').setAttribute('x1',mx.toFixed(2));document.getElementById('x-marker-a').setAttribute('x2',mx.toFixed(2));
    document.getElementById('a-point').setAttribute('cx',mx.toFixed(2));document.getElementById('a-point').setAttribute('cy',Ya(cur.aRamp).toFixed(2));
    document.getElementById('a-plot-label').textContent='Gold: A_ramp(X) · gestrichelt: ln(X)+c₀ · [1, '+xMax+']'+(inPlot?'':' (X<1 außerhalb Plotbereich)');
    const rVals=samples.map(s=>s.r).concat([0]);let rLo=Math.min(...rVals),rHi=Math.max(...rVals);const rPad=(rHi-rLo)*0.1||0.1;rLo-=rPad;rHi+=rPad;
    const Yr=v=>162-(v-rLo)/(rHi-rLo)*126;
    const zY=Yr(0);document.getElementById('r-zero-line').setAttribute('y1',zY.toFixed(2));document.getElementById('r-zero-line').setAttribute('y2',zY.toFixed(2));
    document.getElementById('r-curve').setAttribute('d',samples.map((s,i)=>(i?'L':'M')+Xpx(s.x).toFixed(2)+' '+Yr(s.r).toFixed(2)).join(' '));
    document.getElementById('x-marker-r').setAttribute('x1',mx.toFixed(2));document.getElementById('x-marker-r').setAttribute('x2',mx.toFixed(2));
    document.getElementById('r-point').setAttribute('cx',mx.toFixed(2));document.getElementById('r-point').setAttribute('cy',Yr(cur.rCheb===null?0:cur.rCheb).toFixed(2));
    document.getElementById('r-plot-label').textContent='Grün: R_cheb(c₀,X) · [1, '+xMax+'] · Bereich '+rLo.toFixed(3)+' … '+rHi.toFixed(3)+(inPlot?'':' (X<1 außerhalb Plotbereich)');
  }
  const notes=['Definition A_ramp: Summe über 1..floor(X).','Randfall X<=1 und X=2: Rampenfaktor tilgt den Beitrag bei X=n.','X=3 liefert exakt log(2)/6; für X>0 alle Summanden >=0.','A_ramp_eq_integral_psi: Integral über psi(t)/t^2.','hasDerivAt_A_ramp_of_not_nat: Ableitung außerhalb ganzer Zahlen.','R_cheb konsumiert A_ramp; keine Zirkularität.'];
  function update(overrideX){
    const x=typeof overrideX==='number'?overrideX:Number(xSlider.value);
    if(!Number.isFinite(x)||x<=0||x>MAX_N){document.getElementById('calc').textContent='Ungültige Eingabe: 0 < X <= 500.';return;}
    const e=evalAt(x);updatePlots(e);
    document.getElementById('calc').textContent='X='+String(Number(x.toPrecision(12)))+'\nfloor(X)='+e.fl+'\npsi_nat(X)='+fmt(e.psi)+'\nA_ramp(X)='+fmt(e.aRamp)+'\nIntegralPsi='+fmt(e.intPsi)+'\nIntegralResiduum='+(e.intRes===null?'—':fmt(e.intRes))+"\nA_ramp'(X)="+fmt(e.derivA)+'\nR_cheb(c0,X)='+fmt(e.rCheb)+"\nR_cheb'(c0,X)="+fmt(e.derivR)+'\nSum(Lambda/n)='+fmt(e.harm)+'\npsi(X)/X='+fmt(e.psiOverX);
    for(let i=0;i<6;i++)document.getElementById('step-panel-'+i).style.borderColor=i===currentStep?'var(--proof-accent)':'var(--line)';
    document.getElementById('sync-note').textContent=notes[currentStep]+(manual?' Manuelle Parameter bleiben erhalten.':' Player-Preset aktiv.');
  }
  xSlider.oninput=()=>{manual=true;update();};
  document.querySelectorAll('.controls button[data-x]').forEach(b=>b.onclick=()=>{const xv=Number(b.dataset.x);xSlider.value=String(xv);manual=true;update(xv);});
  player.addEventListener('proofstep',event=>{const detail=event.detail||{},requested=Number.isInteger(detail.index)?detail.index:0;currentStep=Math.max(0,Math.min(5,requested));if(!manual){const presets=[30,2,3,15.5,12.5,100];xSlider.value=String(presets[currentStep]);update(presets[currentStep]);}else{update();}});
  document.getElementById('copy-proof').onclick=async()=>{const status=document.getElementById('copy-status');try{await navigator.clipboard.writeText(document.getElementById('lean-proof').textContent);status.textContent='Kopiert.';}catch(err){status.textContent='Kopieren nicht verfügbar; bitte manuell auswählen.';}};
  buildTable();
  update(30);
'''

page = prefix + body + footer + "<script>\n(function(){\n" + script + "\n})();\n</script></body></html>"
page = (page
        .replace("%%ELAB%%", elab)
        .replace("%%TYPE_DEPS%%", type_deps)
        .replace("%%PROOF_DEPS%%", proof_deps)
        .replace("%%REFERENCE_ROWS%%", reference_rows)
        .replace("%%JUMP_ROWS%%", jump_rows)
        .replace("%%LEAN%%", lean)
        .replace("%%TARGET_BYTES%%", str(target_byte_len))
        .replace("%%TARGET_SHA%%", target_sha)
        .replace("%%RUN_SHA8%%", run_sha8)
        .replace("%%CONTROL_SHA8%%", control_sha8)
        .replace("%%PIN_SHA8%%", pin_sha8)
        .replace("%%X_VALUES_JS%%", x_values_js))

out = ROOT / "proofs/chebyshev-ramp-a-ramp.html"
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
