#!/usr/bin/env python3
"""Build the individual proof page for one_le_gammarec-b6b8de8aa6.

Injects the byte-exact Lean source and the genuine trustLevel-0 kernel record
into the authored AM-GM page.  Fails closed on any hash mismatch.
"""
from __future__ import annotations

import hashlib
import html
import json
import os
from pathlib import Path
from portal_shell import migrate_html

ROOT = Path(__file__).resolve().parent.parent
REPO = Path(os.environ.get("BEWEISE_REPO", str(ROOT.parent / "beweise-repo")))
SOURCE_REL = "forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean"
DEP_REL = "forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DiscreteSagnacTicks.lean"
SOURCE_SHA = "b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82"
DEP_SHA = "6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
PIN = ROOT / "data/proof-atlas/kernel-exports/ssz_v26_freq_one_le_gammarec.jsonl"
OUT = ROOT / "proofs/ssz-v26-freq-one-le-gammarec.html"
EV = "data/proof-atlas/evidence/v26_freq_onele_b64ceaa0_0bf3722"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    source_path = REPO / SOURCE_REL
    dep_path = REPO / DEP_REL
    assert sha(source_path) == SOURCE_SHA, "target source hash mismatch"
    assert sha(dep_path) == DEP_SHA, "dependency source hash mismatch"
    source = source_path.read_text(encoding="utf-8")
    records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines()
               if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == "SSZ.V26.Freq.one_le_gammaRec"
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    type_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["proofDeps"])
    elaborated = html.escape(rec["elaboratedType"])
    source_html = html.escape(source)
    github = f"https://github.com/error-wtf/beweise/blob/{COMMIT}/{SOURCE_REL}"

    page = f"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico">
<title>one_le_gammaRec – interaktiver AM-GM-Beweis (γ ≥ 1)</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html">Proof Atlas</a> · <a href="../index.html">Portal-Übersicht</a> · <a href="ssz-v26-freq-betarec-sq-add-drec-sq.html">Schwester-Seite β²+D²=1</a></nav>
<header id="theorem-detail"><span class="badge">KERNEL_AUDITED · UNBEDINGT IM FORMALEN KONTEXT</span>
<h1><code>SSZ.V26.Freq.one_le_gammaRec</code></h1>
<p class="muted">Eigene Beweisseite · beweise@<code>0bf3722</code> · DynamicReciprocalFrequencyReconstruction.lean:111–126<br>
Quell-SHA-256: <code>{SOURCE_SHA}</code></p>
<p><a href="{github}#L111-L126">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_one_le_gammarec.jsonl">Kernel-Export (Pin)</a> · <a href="../{EV}/receipt.json">Prüf-Receipt</a> · <a href="../{EV}/run1/reproduction.json">Reproduktion Lauf 1</a> · <a href="../{EV}/run2/reproduction.json">Lauf 2</a></p></header>

<section class="panel"><h2>1. Exakte Aussage, Voraussetzungen und Definitionen</h2>
<pre>theorem one_le_gammaRec : 1 ≤ gammaRec R := by
  have hsqrt_mul : Real.sqrt (R.fPlus * R.fMinus) =
      Real.sqrt R.fPlus * Real.sqrt R.fMinus :=
    Real.sqrt_mul (le_of_lt R.hfPlus) R.fMinus
  have hsq1 : (Real.sqrt R.fPlus) ^ 2 = R.fPlus := Real.sq_sqrt (le_of_lt R.hfPlus)
  have hsq2 : (Real.sqrt R.fMinus) ^ 2 = R.fMinus := Real.sq_sqrt (le_of_lt R.hfMinus)
  have hamgm : 2 * Real.sqrt (R.fPlus * R.fMinus) ≤ R.fPlus + R.fMinus := by
    rw [hsqrt_mul]
    have hnonneg : 0 ≤ (Real.sqrt R.fPlus - Real.sqrt R.fMinus) ^ 2 := by positivity
    nlinarith
  rw [gammaRec_eq_div R]
  apply (one_le_div (by linarith [R.hf0] : 0 &lt; 2 * R.f0)).mpr
  calc
    (2 : ℝ) * R.f0 = 2 * Real.sqrt (R.fPlus * R.fMinus) := by
      rw [sqrt_fPlus_fMinus R]
    _ ≤ R.fPlus + R.fMinus := hamgm</pre>
<p class="formula">Behauptung: 1 ≤ γ &nbsp; mit &nbsp; γ = (f₊+f₋)/(2√(f₊·f₋)).</p>
<p>Die Struktur <code>RecipDoppler</code> (Zeilen 35–42) liefert <code>0 &lt; fPlus</code>,
<code>0 &lt; fMinus</code>, <code>0 &lt; f0</code> und <code>fPlus * fMinus = f0 ^ 2</code>.
Die Definition <code>gammaRec</code> steht in Zeile 50.</p>
<p><strong>Abhängigkeiten dieses Beweises (ehrlich abgegrenzt):</strong> Verwendet werden
<code>hfPlus</code>, <code>hfMinus</code> und <code>hf0</code> direkt sowie die Schwester-Theoreme
<code>gammaRec_eq_div</code> und <code>sqrt_fPlus_fMinus</code>. Über
<code>sqrt_fPlus_fMinus</code> (dessen Beweis <code>R.hprod</code> benutzt) geht die
Produktidentität f₊·f₋ = f₀² <strong>transitiv</strong> in diesen Beweis ein — anders als bei der
Schwester-Einheit <a href="ssz-v26-freq-betarec-sq-add-drec-sq.html">β²+D²=1</a>, die ohne
<code>hf0</code>/<code>hprod</code> auskommt. <code>fSum_pos</code> wird hier nicht verwendet.
Die Doppler-Beziehung bleibt dennoch eine <strong>angenommene Strukturhypothese</strong>, keine
aus der Physik abgeleitete Aussage.</p>
<h3>Elaborierter Typ (Kernel-Export, trustLevel 0)</h3>
<pre>{elaborated}</pre>
<table><tr><th>Prüfung</th><th>Evidenz</th></tr>
<tr><td>Frischer Compile</td><td>Zielmodul + direkte Importabhängigkeit, <code>-DwarningAsError=true</code>, Exit 0, <a href="../{EV}/run1/compile.log">compile.log</a> (endet <code>ENDE 0</code>)</td></tr>
<tr><td>Kernel/Typ</td><td>Elaborierter Typ, typeDeps/proofDeps und Axiome im <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_one_le_gammarec.jsonl">Pin-Record</a>; Erzeugung durch <code>scripts/export_kernel_deps.lean</code> mit trustLevel 0</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; Ziel-voran-Probe über alle 41 Theoreme/Lemmata des Moduls, 41/41 abgedeckt, kein <code>sorryAx</code>: <a href="../{EV}/run1/axiom-probe.log">axiom-probe.log</a></td></tr>
<tr><td>Reproduktion</td><td>Zwei unabhängige Invocationen von <a href="../scripts/reproduce_v26_freq_onele_unit.py">reproduce_v26_freq_onele_unit.py</a>: alle fünf Textartefakte byte-identisch, beide Olean-Hashes identisch, Zielrecord deep-JSON-gleich mit dem Pin</td></tr>
<tr><td>Mathematischer Review</td><td><span class="ok">Herleitung unabhängig geprüft</span>; <a href="../data/proof-atlas/review/v26-freq-onele.md">Review mit Schema-2-Integritätsaudit</a> und <a href="../data/proof-atlas/review/v26-freq-onele-principles.csv">achtzeiligem Goldset</a></td></tr></table></section>

<section id="visualization"><h2>2. Interaktive Veranschaulichung: arithmetisches vs. geometrisches Mittel</h2><div class="panel">
<p>Parametrisierung wie auf der Schwester-Seite: <span class="formula">u = f₊/f₋ &gt; 0</span>,
<span class="formula">f₊ = f₀·√u, f₋ = f₀/√u</span>. Dann ist das geometrische Mittel
<span class="formula">G = √(f₊·f₋) = f₀</span> und das arithmetische Mittel
<span class="formula">A = (f₊+f₋)/2</span>, also <span class="formula">γ = A/G = (u+1)/(2√u)</span>.
Der Beweis ist genau die AM-GM-Ungleichung <span class="formula">2G ≤ f₊+f₋</span>, äquivalent zu
<span class="formula">(√f₊ − √f₋)² = f₊+f₋ − 2G ≥ 0</span>. Die Balken vergleichen beide Seiten;
die Differenz wird live aus den Frequenzen nachgerechnet, nicht aus der Behauptung gewonnen.</p>
<div class="controls">
<label>log₂(u) <input id="logu" type="range" min="-4" max="4" step="0.05" value="2"></label>
<label>f₀ <input id="f0" type="range" min="1" max="20" step="0.5" value="10"> Hz</label>
</div>
<div class="controls">
<button data-preset="0">u=1 (Gleichheit)</button><button data-preset="1">u=2</button><button data-preset="2">u=4</button>
<button data-preset="-1">u=1/2</button><button data-preset="-2">u=1/4</button>
<span class="small muted">γ(u) = γ(1/u): die Presets u und 1/u liefern denselben Lorentzfaktor.</span>
</div>
<svg viewBox="0 0 520 300" role="img" aria-label="Balkenvergleich 2G gegen f Plus f Minus">
<rect class="plot-background" x="0" y="0" width="520" height="300"/>
<text x="20" y="80" class="label">2·G = 2·√(f₊·f₋) = 2·f₀</text>
<rect id="bar-g" x="20" y="95" width="100" height="34" fill="#78dce8"/>
<text id="label-g" x="20" y="150" class="label"></text>
<text x="20" y="185" class="label">f₊ + f₋ = 2·A</text>
<rect id="bar-s" x="20" y="200" width="100" height="34" fill="#7ee2a8"/>
<text id="label-s" x="20" y="255" class="label"></text>
<line x1="20" y1="275" x2="500" y2="275" stroke="#8ea4c7"/>
</svg>
<pre id="calc" class="viz-output"></pre>
<p class="small">Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: Wurzelprodukt spalten</span></p>
</div></section>

<section id="proof-player" class="proof-player"><h2>3. Vollständige Herleitung mit Proof Player (5 Schritte)</h2><div class="panel">
<p class="small muted">Die Schritte folgen der tatsächlichen Taktikfolge des Lean-Beweises; jede Formel
ist das tatsächliche Zwischenziel, es werden keine formalen Ziele erfunden.</p>
<div class="controls"><button id="prev">◀ Zurück</button><button id="next">Weiter ▶</button><button id="play">Automatisch ▶</button><button id="reset">↺ Neustart</button><button id="fullscreen">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="4" value="0" style="width:100%" aria-label="Beweisschritt">
<article class="step" data-formula="Schritt 1: √(f₊·f₋) = √f₊ · √f₋"><h3>1. Das Wurzelprodukt spalten</h3>
<p class="formula">hsqrt_mul: √(f₊·f₋) = √f₊ · √f₋</p>
<p><code>Real.sqrt_mul (le_of_lt R.hfPlus) R.fMinus</code> spaltet die Wurzel des Produkts —
zulässig wegen <code>0 ≤ f₊</code>. Die Visualisierung zeigt ab hier G = √f₊·√f₋ = f₀.</p>
<pre>have hsqrt_mul : Real.sqrt (R.fPlus * R.fMinus) =
    Real.sqrt R.fPlus * Real.sqrt R.fMinus :=
  Real.sqrt_mul (le_of_lt R.hfPlus) R.fMinus</pre></article>
<article class="step" data-formula="Schritt 2: (√f₊)² = f₊ und (√f₋)² = f₋"><h3>2. Die Wurzelquadrate auflösen</h3>
<p class="formula">hsq1: (√f₊)² = f₊ &nbsp;·&nbsp; hsq2: (√f₋)² = f₋</p>
<p><code>Real.sq_sqrt</code> mit den Positivitätshypothesen liefert die beiden Quadrier-Identitäten,
die <code>nlinarith</code> im nächsten Schritt verbraucht.</p>
<pre>have hsq1 : (Real.sqrt R.fPlus) ^ 2 = R.fPlus := Real.sq_sqrt (le_of_lt R.hfPlus)
have hsq2 : (Real.sqrt R.fMinus) ^ 2 = R.fMinus := Real.sq_sqrt (le_of_lt R.hfMinus)</pre></article>
<article class="step" data-formula="Schritt 3: AM-GM-Kern 2√(f₊·f₋) ≤ f₊+f₋"><h3>3. Der AM-GM-Kern: ein Quadrat ist nichtnegativ</h3>
<p class="formula">hamgm: 2·√(f₊·f₋) ≤ f₊ + f₋</p>
<p>Nach <code>rw [hsqrt_mul]</code> lautet das Ziel 2·√f₊·√f₋ ≤ f₊+f₋. Mit
<code>hnonneg : 0 ≤ (√f₊ − √f₋)²</code> (<code>positivity</code>) und <code>nlinarith</code>
(unter Verwendung von hsq1/hsq2) folgt es aus
<span class="formula">(√f₊−√f₋)² = f₊+f₋−2√f₊√f₋ ≥ 0</span>. Genau diese Differenz zeigt der
Balkenvergleich in der Visualisierung.</p>
<pre>have hamgm : 2 * Real.sqrt (R.fPlus * R.fMinus) ≤ R.fPlus + R.fMinus := by
  rw [hsqrt_mul]
  have hnonneg : 0 ≤ (Real.sqrt R.fPlus - Real.sqrt R.fMinus) ^ 2 := by positivity
  nlinarith</pre></article>
<article class="step" data-formula="Schritt 4: γ in dividierter Form — Ziel 2·f₀ ≤ f₊+f₋"><h3>4. Auf die dividierte Form wechseln (hier geht f₀ ein)</h3>
<p class="formula">Ziel nach rw [gammaRec_eq_div R] und one_le_div: 2·f₀ ≤ f₊ + f₋</p>
<p><code>gammaRec_eq_div</code> formt γ zu (f₊+f₋)/(2·f₀) um; <code>one_le_div</code> mit
<code>0 &lt; 2·f₀</code> (aus <code>R.hf0</code> via <code>linarith</code>) reduziert
1 ≤ (f₊+f₋)/(2f₀) auf 2f₀ ≤ f₊+f₋. An dieser Stelle werden <code>hf0</code> und — über
<code>gammaRec_eq_div</code> — die Produktidentität tatsächlich benutzt.</p>
<pre>rw [gammaRec_eq_div R]
apply (one_le_div (by linarith [R.hf0] : 0 &lt; 2 * R.f0)).mpr</pre></article>
<article class="step" data-formula="Schritt 5: calc — 2f₀ = 2√(f₊f₋) ≤ f₊+f₋"><h3>5. Die calc-Kette schließt den Beweis</h3>
<p class="formula">2·f₀ = 2·√(f₊·f₋) ≤ f₊ + f₋</p>
<p>Der erste calc-Schritt benutzt <code>sqrt_fPlus_fMinus</code> (√(f₊·f₋) = f₀, dessen Beweis
die Produktidentität <code>hprod</code> verwendet), der zweite ist genau <code>hamgm</code> aus
Schritt 3. Damit ist 1 ≤ γ bewiesen; Gleichheit gilt genau dann, wenn √f₊ = √f₋, also f₊ = f₋.</p>
<pre>calc
  (2 : ℝ) * R.f0 = 2 * Real.sqrt (R.fPlus * R.fMinus) := by
    rw [sqrt_fPlus_fMinus R]
  _ ≤ R.fPlus + R.fMinus := hamgm</pre></article>
</div></section>

<section><h2>4. Berechenbare Beispiele (exakt)</h2><div class="panel">
<table><tr><th>u = f₊/f₋</th><th>f₀ = G</th><th>f₊</th><th>f₋</th><th>A = (f₊+f₋)/2</th><th>γ = A/G</th><th>A − G</th><th>(√f₊−√f₋)² = f₊+f₋−2G</th></tr>
<tr><td>1</td><td>10</td><td>10</td><td>10</td><td>10</td><td><strong>1 (Gleichheit)</strong></td><td>0</td><td>0</td></tr>
<tr><td>4</td><td>10</td><td>20</td><td>5</td><td>25/2</td><td>5/4</td><td>5/2</td><td>5</td></tr>
<tr><td>1/4</td><td>10</td><td>5</td><td>20</td><td>25/2</td><td>5/4</td><td>5/2</td><td>5</td></tr>
<tr><td>2</td><td>10</td><td>10√2</td><td>5√2</td><td>15√2/2</td><td>3√2/4</td><td>15√2/2 − 10</td><td>15√2 − 20</td></tr></table>
<p class="small">u=4 und u=1/4 liefern denselben γ-Wert (Symmetrie γ(u)=γ(1/u)), aber vertauschte
Frequenzen. Bei u=1 ist genau der Gleichheitsfall der AM-GM-Ungleichung erreicht; für u≠1 gilt
strikt γ&gt;1. Die Presets der Visualisierung reproduzieren diese Zeilen exakt.</p></div></section>

<section><h2>5. Grenzfälle und Gegenbeispiele</h2><div class="grid">
<div class="panel"><h3>Grenzfälle</h3><ul>
<li><code>u=1</code> (f₊=f₋): γ=1, der Gleichheitsfall; zugleich β=0 und D=1 (Schwester-Seite).</li>
<li><code>u→∞</code> oder <code>u→0⁺</code>: γ=(u+1)/(2√u) → ∞ — der Lorentzfaktor ist im Gegensatz
zu β∈(−1,1) <strong>unbeschränkt</strong>; endliche Frequenzen liefern endliche γ&gt;1.</li>
<li>γ(u)=γ(1/u): Vertauschen der beiden Frequenzen ändert γ nicht.</li>
<li>Mit <code>gammaRec_pos</code> folgt 0&lt;1≤γ; mit <code>dRec_eq_inv_gammaRec</code> folgt 0&lt;D≤1.</li></ul></div>
<div class="panel"><h3>Gegenbeispiele bei verletzten Voraussetzungen</h3><ul>
<li><code>f₊=2, f₋=−1</code> (verletzt <code>hfMinus</code>): Lean setzt <code>Real.sqrt(−2)=0</code>,
damit Nenner 2·0=0 und <code>gammaRec = 1/0 = 0</code> (Division durch null ist in Lean 0);
die Behauptung 1≤0 wäre <strong>falsch</strong>.</li>
<li><code>f₊=1, f₋=−1</code>: Zähler 0, Nenner 0, also γ=0/0=0; wieder 1≤0 falsch.</li>
<li>Ohne <code>hf0</code> wäre außerdem der Schritt <code>one_le_div</code> in Schritt 4 nicht
zulässig. Die Hypothesen sind tragend, nicht dekorativ.</li></ul></div></div></section>

<section><h2>6. Tatsächliche formale Abhängigkeiten, Axiome und Prüfbelege</h2><div class="panel">
<p><strong>Direkte Importabhängigkeit:</strong> <a href="https://github.com/error-wtf/beweise/blob/{COMMIT}/{DEP_REL}">DiscreteSagnacTicks.lean</a>
(SHA-256 <code>{DEP_SHA}</code>), die ihrerseits nur Mathlib importiert. Der Kernel-Record listet
<strong>typeDeps</strong> ({len(rec["typeDeps"])} Einträge) und <strong>proofDeps</strong>
({len(rec["proofDeps"])} Einträge) getrennt; die syntaktischen Domain-<code>deps</code> des Atlas
werden nicht als formale Beweisabhängigkeiten ausgegeben. In den proofDeps enthalten sind unter
anderem <code>hfPlus</code>, <code>hfMinus</code>, <code>hf0</code>, <code>gammaRec_eq_div</code>,
<code>sqrt_fPlus_fMinus</code>, <code>Real.sqrt_mul</code>, <code>Real.sq_sqrt</code> und
<code>one_le_div</code>; <code>fSum_pos</code> und <code>hprod</code> (direkt) fehlen — die
Produktidentität wirkt transitiv über <code>sqrt_fPlus_fMinus</code>.</p>
<details><summary>typeDeps ({len(rec["typeDeps"])} Einträge, vollständig)</summary><ul>{type_deps}</ul></details>
<details><summary>proofDeps ({len(rec["proofDeps"])} Einträge, vollständig)</summary><ul>{proof_deps}</ul></details>
<p><strong>Axiome des Ziels:</strong> genau <code>Classical.choice</code>, <code>Quot.sound</code>,
<code>propext</code> — deckungsgleich mit der Whitelist. Die Ziel-voran-Axiomprobe deckt alle 41
Theoreme/Lemmata des Moduls ab (41/41, kein <code>sorryAx</code>). <strong>Prüfbelege:</strong>
<a href="../{EV}/run1/compile.log">Compile</a> ·
<a href="../{EV}/run1/kernel-export.raw.log">Kernel-Export roh</a> ·
<a href="../{EV}/run1/axiom-probe.log">Axiomprobe</a> ·
<a href="../{EV}/run1/target.jsonl">Zielrecord</a> ·
<a href="../{EV}/receipt.json">Receipt</a> ·
<a href="../{EV}/reproduction-inputs.json">Fixed Inputs</a>.
Zwei unabhängige Reproduktionsläufe erzeugten byte-identische Artefakte und identische
Olean-Hashes; der Zielrecord ist deep-JSON-gleich mit dem Pin. <strong>Nicht behauptet:</strong>
ein unabhängiger Nanoda-Replay, eine externe Drittprüfung oder ein Gesamt-Repository-Build.</p></div></section>

<section><h2>7. Vollständiger Original-Lean-Code (byte-exakt)</h2><div class="panel">
<p class="small">Gesamte Datei <code>DynamicReciprocalFrequencyReconstruction.lean</code>, {len(source.encode("utf-8"))} Bytes,
SHA-256 <code>{SOURCE_SHA}</code>, Stand Commit <code>0bf3722</code>. Das Theorem steht in Zeilen 111–126.</p>
<details><summary>Gesamte Quelle anzeigen</summary><pre>{source_html}</pre></details></div></section>

<section><h2>8. Wissenschaftliche Bedeutung, Gültigkeitsgrenzen und Historie</h2><div class="panel">
<p>γ≥1 ist die typische Lorentzfaktor-Bedingung: Zusammen mit
<a href="ssz-v26-freq-betarec-sq-add-drec-sq.html">β²+D²=1</a> und
<code>dRec_eq_inv_gammaRec</code> (D=1/γ) legt sie die Geometrie des rekonstruierten
Parameterbereichs fest — der Punkt (β,D) liegt auf dem oberen Einheitshalbkreis und γ=1/D≥1.
Der Gleichheitsfall γ=1 entspricht genau f₊=f₋, also β=0 (ruhende Symmetrie der beiden
Frequenzen). Der Beweis ist eine saubere Formalisierung der AM-GM-Ungleichung über
<code>positivity</code> und <code>nlinarith</code>, ohne zusätzliche Axiome.</p>
<p><strong>Gültigkeitsgrenzen:</strong> Die reziproke Doppler-Beziehung f₊·f₋=f₀² ist eine
Hypothese der Struktur und geht hier über <code>sqrt_fPlus_fMinus</code> transitiv ein; aus
diesem Theorem folgt keine unabhängige physikalische Uhrenselektion, keine Aussage über
Messanordnungen und keine empirische Bestätigung. Beschleunigungsrekonstruktion,
Eigenzeitintegral und Konvergenz der diskreten Approximation sind nicht Gegenstand dieses
Theorems.</p>
<p><strong>Quellenrevision und Historie:</strong> Das Theorem wurde in Commit <code>e033990</code>
(„algebraischer Kern“, 28/28 Sätze) eingeführt und ist in der aktuellen Fassung am HEAD
<code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code> unverändert enthalten
(Quell-SHA-256 <code>{SOURCE_SHA}</code>; der Modul wurde in <code>2dc7467</code> um die Dynamik
erweitert). Ältere kuratierte Fassungen dieser Deklaration existieren nicht; dieser Datensatz
ist die erste individuelle Kuration.</p></div></section>

<section><h2>9. English version</h2><div class="panel">
<h3>Statement</h3>
<p>For any <code>RecipDoppler</code> structure <code>R</code> — positive reals <code>fPlus</code>,
<code>fMinus</code>, <code>f0</code> with <code>fPlus·fMinus = f0²</code> — the reconstructed
Lorentz factor <code>γ = (f₊+f₋)/(2√(f₊·f₋))</code> satisfies <strong>1 ≤ γ</strong>.
The proof uses <code>hfPlus</code>, <code>hfMinus</code>, <code>hf0</code> directly and the
sibling theorems <code>gammaRec_eq_div</code> and <code>sqrt_fPlus_fMinus</code>; the product
identity enters transitively through <code>sqrt_fPlus_fMinus</code> (unlike the sibling unit
β²+D²=1, which needs neither <code>hf0</code> nor <code>hprod</code>). <code>fSum_pos</code> is
not used.</p>
<h3>Derivation (matching the actual Lean tactics)</h3>
<ol>
<li><code>Real.sqrt_mul</code>: √(f₊·f₋) = √f₊·√f₋.</li>
<li><code>Real.sq_sqrt</code> twice: (√f₊)²=f₊, (√f₋)²=f₋.</li>
<li>AM-GM core: with <code>hnonneg : 0 ≤ (√f₊−√f₋)²</code> (<code>positivity</code>) and
<code>nlinarith</code>, conclude 2√(f₊·f₋) ≤ f₊+f₋.</li>
<li><code>rw [gammaRec_eq_div]</code> and <code>one_le_div</code> with <code>0 &lt; 2·f₀</code>
(from <code>hf0</code>): goal becomes 2·f₀ ≤ f₊+f₋.</li>
<li><code>calc</code>: 2f₀ = 2√(f₊·f₋) (by <code>sqrt_fPlus_fMinus</code>) ≤ f₊+f₋ (by AM-GM). ∎</li></ol>
<h3>Examples and limits</h3>
<p>With u=f₊/f₋ and f₀=10: u=1 gives γ=1 (equality case of AM-GM); u=4 gives f₊=20, f₋=5,
A=25/2, G=10, γ=5/4, A−G=5/2 and (√f₊−√f₋)²=5; u=1/4 gives the same γ=5/4 (symmetry
γ(u)=γ(1/u)); u=2 gives γ=3√2/4. As u→∞ or u→0⁺, γ→∞ — unlike β, the Lorentz factor is
unbounded. Violating positivity breaks the statement: f₊=2, f₋=−1 yields γ=1/0=0 in Lean
(division by zero is 0 and <code>Real.sqrt</code> of a negative number is 0), so 1≤γ would be
false; this shows the hypotheses are load-bearing.</p>
<h3>Scope</h3>
<p>The reciprocal Doppler relation is an assumption of the structure and enters transitively via
<code>sqrt_fPlus_fMinus</code>. The theorem proves an exact inequality inside the formal context;
it does not select a physical clock, does not validate a measurement setup and claims no empirical
confirmation. Formal evidence: fresh compile with <code>-DwarningAsError=true</code>, trustLevel-0
kernel export, target-first axiom probe over all 41 module theorems (only <code>propext</code>,
<code>Classical.choice</code>, <code>Quot.sound</code>, no <code>sorryAx</code>), and two
byte-identical independent reproduction runs with pin equality. No independent Nanoda replay or
external third-party review is claimed.</p></div></section>
</main><script>
(function(){{
var logu=document.getElementById('logu'),f0el=document.getElementById('f0');
var presets={{'0':0,'1':1,'2':2,'-1':-1,'-2':-2}};
function gcd(a,b){{a=Math.abs(a);b=Math.abs(b);while(b){{var t=a%b;a=b;b=t;}}return a||1;}}
function perfectSquareRoot(x){{if(x<0)return null;var r=Math.round(Math.sqrt(x));return r*r===x?r:null;}}
function rationalSqrt(u){{
  var found=null;
  for(var q=1;q<=64&&!found;q++){{var p=u*q;if(Math.abs(p-Math.round(p))<1e-12){{
    p=Math.round(p);var rp=perfectSquareRoot(p),rq=perfectSquareRoot(q);
    if(rp!==null&&rq!==null)found={{n:rp,d:rq}};}}}}
  return found;
}}
function frac(n,d){{var g=gcd(n,d);n/=g;d/=g;if(d<0){{n=-n;d=-d;}}return d===1?String(n):n+'/'+d;}}
function update(){{
  var u=Math.pow(2,Number(logu.value)),f0=Number(f0el.value);
  var sq=Math.sqrt(u),fPlus=f0*sq,fMinus=f0/sq;
  var G=Math.sqrt(fPlus*fMinus),A=(fPlus+fMinus)/2,gamma=A/G;
  var diff=fPlus+fMinus-2*G; /* = (sqrt(fPlus)-sqrt(fMinus))^2 */
  var scale=440/Math.max(fPlus+fMinus,2*G);
  document.getElementById('bar-g').setAttribute('width',Math.max(2,2*G*scale));
  document.getElementById('bar-s').setAttribute('width',Math.max(2,(fPlus+fMinus)*scale));
  document.getElementById('label-g').textContent='2G='+(2*G).toFixed(6);
  document.getElementById('label-s').textContent='f₊+f₋='+(fPlus+fMinus).toFixed(6)+'  (Differenz '+diff.toExponential(3)+' ≥ 0)';
  var lines=['u=f₊/f₋='+u.toFixed(6)+',  f₀='+f0.toFixed(2)+' Hz',
    'f₊='+fPlus.toFixed(9)+',  f₋='+fMinus.toFixed(9),
    'G=√(f₊·f₋)='+G.toFixed(9)+'  (f₀='+f0.toFixed(9)+', Differenz '+(G-f0).toExponential(3)+')',
    'A=(f₊+f₋)/2='+A.toFixed(9),
    'γ=A/G='+gamma.toFixed(9)+',  γ−1='+(gamma-1).toExponential(3)+' (≥ 0)',
    '(√f₊−√f₋)²=f₊+f₋−2G='+diff.toFixed(9)+'  (≥ 0)'];
  var rs=rationalSqrt(u);
  if(rs&&Math.abs((rs.n*rs.n)/(rs.d*rs.d)-u)>1e-9)rs=null;
  if(rs&&Math.abs(f0-Math.round(f0))<1e-12){{
    var F0=Math.round(f0);
    var fpN=F0*rs.n,fpD=rs.d,fmN=F0*rs.d,fmD=rs.n;
    var sumN=fpN*fmD+fmN*fpD,sumD=fpD*fmD;       /* fPlus+fMinus = sumN/sumD */
    /* A = sumN/(2*sumD), G = F0, gamma = sumN/(2*sumD*F0) */
    var aN=sumN,aD=2*sumD;
    var gN=sumN,gD=2*sumD*F0;
    lines.push('exakt: f₊='+frac(fpN,fpD)+', f₋='+frac(fmN,fmD)+', A='+frac(aN,aD)+
      ', G='+F0+', γ='+frac(gN,gD));
    lines.push('exakt: A−G='+frac(sumN-2*F0*sumD,2*sumD)+', (√f₊−√f₋)²=f₊+f₋−2G='+frac(sumN-2*F0*sumD,sumD));
  }}
  document.getElementById('calc').textContent=lines.join('\\n');
}}
document.querySelectorAll('[data-preset]').forEach(function(b){{
  b.onclick=function(){{logu.value=String(presets[b.getAttribute('data-preset')]);f0el.value='10';update();}};}});
logu.oninput=update;f0el.oninput=update;
document.querySelector('.proof-player').addEventListener('proofstep',function(e){{
  var f=e.detail.step.getAttribute('data-formula');
  document.getElementById('step-formula').textContent=f;
}});
update();}})();
</script></body></html>
"""
    page = migrate_html(page, ROOT, OUT)
    OUT.write_text(page, encoding="utf-8")
    print("PAGE", OUT, len(page.encode("utf-8")), sha(OUT))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
