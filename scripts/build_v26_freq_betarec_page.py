#!/usr/bin/env python3
"""Build the individual proof page for betarec_sq_add_drec_sq-eccf303f41.

Injects the byte-exact Lean source and the genuine trustLevel-0 kernel record
into the authored mathematical page.  Fails closed on any hash mismatch.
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
PIN = ROOT / "data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_sq_add_drec_sq.jsonl"
OUT = ROOT / "proofs/ssz-v26-freq-betarec-sq-add-drec-sq.html"
EV = "data/proof-atlas/evidence/v26_freq_betarec_b64ceaa0_0bf3722"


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
    assert rec["name"] == "SSZ.V26.Freq.betaRec_sq_add_dRec_sq"
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    type_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["proofDeps"])
    elaborated = html.escape(rec["elaboratedType"])
    source_html = html.escape(source)
    github = f"https://github.com/error-wtf/beweise/blob/{COMMIT}/{SOURCE_REL}"

    page = f"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico">
<title>betaRec_sq_add_dRec_sq – interaktiver Einheitskreisbeweis in Frequenzform</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html">Proof Atlas</a> · <a href="../index.html">Portal-Übersicht</a></nav>
<header id="theorem-detail"><span class="badge">KERNEL_AUDITED · UNBEDINGT IM FORMALEN KONTEXT</span>
<h1><code>SSZ.V26.Freq.betaRec_sq_add_dRec_sq</code></h1>
<p class="muted">Eigene Beweisseite · beweise@<code>0bf3722</code> · DynamicReciprocalFrequencyReconstruction.lean:103–109<br>
Quell-SHA-256: <code>{SOURCE_SHA}</code></p>
<p><a href="{github}#L103-L109">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_sq_add_drec_sq.jsonl">Kernel-Export (Pin)</a> · <a href="../{EV}/receipt.json">Prüf-Receipt</a> · <a href="../{EV}/run1/reproduction.json">Reproduktion Lauf 1</a> · <a href="../{EV}/run2/reproduction.json">Lauf 2</a></p></header>

<section class="panel"><h2>1. Exakte Aussage, Voraussetzungen und Definitionen</h2>
<pre>theorem betaRec_sq_add_dRec_sq : betaRec R ^ 2 + dRec R ^ 2 = 1 := by
  unfold betaRec dRec
  rw [div_pow, div_pow, ← add_div, mul_pow,
    Real.sq_sqrt (le_of_lt (mul_pos R.hfPlus R.hfMinus))]
  rw [div_eq_one_iff_eq (pow_ne_zero 2 (ne_of_gt (fSum_pos R)))]
  ring</pre>
<p class="formula">Behauptung: β² + D² = 1 &nbsp; mit &nbsp; β = (f₊−f₋)/(f₊+f₋), &nbsp; D = 2√(f₊·f₋)/(f₊+f₋).</p>
<p>Die Struktur <code>RecipDoppler</code> (Zeilen 35–42) liefert sämtliche Voraussetzungen: positive Frequenzen
<code>0 &lt; fPlus</code>, <code>0 &lt; fMinus</code>, <code>0 &lt; f0</code> und die Produktidentität
<code>fPlus * fMinus = f0 ^ 2</code>. Die Definitionen stehen in Zeilen 47 (β), 50 (γ) und 53 (D);
<code>fSum_pos</code> (Zeile 58) beweist <code>0 &lt; f₊+f₋</code> aus den beiden Positivitätshypothesen.</p>
<p><strong>Wichtig für die Ehrlichkeit des Beweises:</strong> Für <em>dieses</em> Theorem werden nur
<code>hfPlus</code>, <code>hfMinus</code> und <code>fSum_pos</code> tatsächlich verwendet. <code>hf0</code> und
<code>hprod</code> sind Bestandteil der Struktur und tragen Schwester-Sätze wie <code>sqrt_fPlus_fMinus</code>
und <code>dRec_eq_div</code>; der hiesige algebraische Beweismechanismus braucht die Produktidentität nicht.
Die reziproke Doppler-Beziehung bleibt dennoch eine <strong>Angenommene Hypothese</strong> des Moduls, keine aus der Physik abgeleitete Aussage.</p>
<h3>Elaborierter Typ (Kernel-Export, trustLevel 0)</h3>
<pre>{elaborated}</pre>
<table><tr><th>Prüfung</th><th>Evidenz</th></tr>
<tr><td>Frischer Compile</td><td>Zielmodul + direkte Importabhängigkeit, <code>-DwarningAsError=true</code>, Exit 0, <a href="../{EV}/run1/compile.log">compile.log</a> (endet <code>ENDE 0</code>)</td></tr>
<tr><td>Kernel/Typ</td><td>Elaborierter Typ, typeDeps/proofDeps und Axiome im <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_sq_add_drec_sq.jsonl">Pin-Record</a>; Erzeugung durch <code>scripts/export_kernel_deps.lean</code> mit trustLevel 0</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; Ziel-voran-Probe über alle 41 Theoreme/Lemmata des Moduls, 41/41 abgedeckt, kein <code>sorryAx</code>: <a href="../{EV}/run1/axiom-probe.log">axiom-probe.log</a></td></tr>
<tr><td>Reproduktion</td><td>Zwei unabhängige Invocationen von <a href="../scripts/reproduce_v26_freq_beta_unit.py">reproduce_v26_freq_beta_unit.py</a>: alle fünf Textartefakte byte-identisch, beide Olean-Hashes identisch, Zielrecord deep-JSON-gleich mit dem Pin</td></tr>
<tr><td>Mathematischer Review</td><td><span class="ok">Herleitung unabhängig geprüft</span>; <a href="../data/proof-atlas/review/v26-freq-betarec.md">Review mit Schema-2-Integritätsaudit</a> und <a href="../data/proof-atlas/review/v26-freq-betarec-principles.csv">achtzeiligem Goldset</a></td></tr></table></section>

<section id="visualization"><h2>2. Interaktive Veranschaulichung: der Einheitskreis in Frequenzform</h2><div class="panel">
<p>Parametrisierung über das positive Verhältnis <span class="formula">u = f₊/f₋ &gt; 0</span> und die Referenzfrequenz f₀ &gt; 0:
<span class="formula">f₊ = f₀·√u, &nbsp; f₋ = f₀/√u</span>. Damit gilt die Produktbedingung f₊·f₋ = f₀² konstruktiv, und
<span class="formula">β = (u−1)/(u+1), &nbsp; D = 2√u/(u+1), &nbsp; γ = (u+1)/(2√u)</span>.
Jeder Regler verändert tatsächlich die mathematischen Objekte; das Residuum β²+D²−1 wird live aus den
Frequency-Werten (nicht aus der Kreisgleichung) nachgerechnet.</p>
<div class="controls">
<label>log₂(u) <input id="logu" type="range" min="-4" max="4" step="0.05" value="2"></label>
<label>f₀ <input id="f0" type="range" min="1" max="20" step="0.5" value="10"> Hz</label>
</div>
<div class="controls">
<button data-preset="0">u=1</button><button data-preset="1">u=2</button><button data-preset="2">u=4</button>
<button data-preset="-1">u=1/2</button><button data-preset="-2">u=1/4</button>
<span class="small muted">Dyadische Presets; u=1, 4, 1/4 liefern exakte rationale Frequenzwerte bei f₀=10.</span>
</div>
<svg viewBox="0 0 520 460" role="img" aria-label="Punkt (beta,D) auf dem oberen Einheitshalbkreis">
<line x1="60" y1="360" x2="480" y2="360" stroke="#8ea4c7"/><line x1="270" y1="395" x2="270" y2="30" stroke="#8ea4c7"/>
<path d="M70 360 A200 200 0 0 1 470 360" fill="none" stroke="#ffcc66" stroke-width="3"/>
<line id="beta-line" x1="270" y1="360" x2="270" y2="360" stroke="#78dce8" stroke-width="2"/>
<line id="d-line" x1="270" y1="360" x2="270" y2="360" stroke="#7ee2a8" stroke-width="2"/>
<circle id="point" cx="270" cy="160" r="9" fill="#ff7b72"/>
<text x="478" y="378" class="label">β</text><text x="280" y="42" class="label">D</text>
<text id="point-label" x="285" y="150" class="label">(β,D)</text>
<text x="70" y="378" class="label">−1</text><text x="452" y="378" class="label">+1</text><text x="252" y="172" class="label">1</text>
</svg>
<pre id="calc" class="viz-output"></pre>
<p class="small">Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: Definitionen entfalten</span></p>
</div></section>

<section id="proof-player" class="proof-player"><h2>3. Vollständige Herleitung mit Proof Player (5 Schritte)</h2><div class="panel">
<p class="small muted">Die Schritte folgen der tatsächlichen Taktikfolge des Lean-Beweises. Die Rewrites in Schritt 2 und 3
stehen im Original in <em>einer</em> <code>rw</code>-Kette; sie werden hier der mathematischen Lesbarkeit wegen
auseinandergezogen, ohne die Reihenfolge zu verändern. Es werden keine formalen Zwischenziele erfunden:
jede Formel ist das tatsächliche Ziel nach der jeweiligen Umformung.</p>
<div class="controls"><button id="prev">◀ Zurück</button><button id="next">Weiter ▶</button><button id="play">Automatisch ▶</button><button id="reset">↺ Neustart</button><button id="fullscreen">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="4" value="0" style="width:100%" aria-label="Beweisschritt">
<article class="step" data-formula="Schritt 1: β²+D² mit entfalteten Definitionen"><h3>1. Definitionen entfalten</h3>
<p class="formula">Ziel: ((f₊−f₋)/(f₊+f₋))² + (2√(f₊·f₋)/(f₊+f₋))² = 1</p>
<p><code>unfold betaRec dRec</code> ersetzt die beiden definierten Größen durch ihre Frequenzformeln.
Die Visualisierung zeigt genau diese beiden Größen als Punkt (β,D) auf dem Einheitshalbkreis.</p>
<pre>unfold betaRec dRec</pre></article>
<article class="step" data-formula="Schritt 2: gemeinsamer Nenner (f₊+f₋)²"><h3>2. Brüche quadrieren und gemeinsamen Nenner bilden</h3>
<p class="formula">Ziel: ((f₊−f₋)² + (2√(f₊·f₋))²) / (f₊+f₋)² = 1</p>
<p><code>div_pow</code> zieht das Quadrieren in Zähler und Nenner beider Brüche; <code>← add_div</code>
fasst die beiden Brüche mit demselben Nenner (f₊+f₋)² zu einem einzigen Bruch zusammen.</p>
<pre>rw [div_pow, div_pow, ← add_div, …]</pre></article>
<article class="step" data-formula="Schritt 3: Wurzel quadriert — Zähler (f₊−f₋)² + 4·f₊·f₋"><h3>3. Die Wurzel quadrieren (Positivität trägt)</h3>
<p class="formula">Ziel: ((f₊−f₋)² + 4·f₊·f₋) / (f₊+f₋)² = 1</p>
<p><code>mul_pow</code> macht aus (2√(f₊·f₋))² zunächst 2²·(√(f₊·f₋))² = 4·(√(f₊·f₋))².
<code>Real.sq_sqrt</code> ersetzt (√(f₊·f₋))² durch f₊·f₋ — zulässig, weil
<code>mul_pos R.hfPlus R.hfMinus</code> die Nichtnegativität des Produkts liefert.
Hier gehen die Positivitätshypothesen tatsächlich in den Beweis ein.</p>
<pre>rw […, mul_pow, Real.sq_sqrt (le_of_lt (mul_pos R.hfPlus R.hfMinus))]</pre></article>
<article class="step" data-formula="Schritt 4: Nenner ≠ 0 — Ziel ohne Bruch"><h3>4. Den Nenner für ungleich null erklären</h3>
<p class="formula">Ziel: (f₊−f₋)² + 4·f₊·f₋ = (f₊+f₋)²</p>
<p><code>fSum_pos R</code> liefert 0 &lt; f₊+f₋, also (f₊+f₋)² ≠ 0 (<code>pow_ne_zero</code>, <code>ne_of_gt</code>).
<code>div_eq_one_iff_eq</code> darf daher den Bruch mit 1 gleichsetzen und multipliziert den Nenner auf die rechte Seite.
Ohne diese Voraussetzung wäre der Schritt unzulässig.</p>
<pre>rw [div_eq_one_iff_eq (pow_ne_zero 2 (ne_of_gt (fSum_pos R)))]</pre></article>
<article class="step" data-formula="Schritt 5: ring schließt — (f₊−f₋)²+4f₊f₋ = (f₊+f₋)²"><h3>5. Binomische Ringidentität schließt den Beweis</h3>
<p class="formula">(f₊−f₋)² + 4f₊f₋ = f₊²−2f₊f₋+f₋²+4f₊f₋ = f₊²+2f₊f₋+f₋² = (f₊+f₋)²</p>
<p><code>ring</code> normalisiert beide Seiten zu demselben Polynom. Damit ist die Identität bewiesen;
der Punkt (β,D) liegt für jede zulässige Frequenzwahl exakt auf dem Einheitskreis.</p>
<pre>ring</pre></article>
</div></section>

<section><h2>4. Berechenbare Beispiele (exakt)</h2><div class="panel">
<table><tr><th>u = f₊/f₋</th><th>f₀</th><th>f₊</th><th>f₋</th><th>β</th><th>D</th><th>γ</th><th>β²+D²</th></tr>
<tr><td>1</td><td>10</td><td>10</td><td>10</td><td>0</td><td>1</td><td>1</td><td>0+1 = 1</td></tr>
<tr><td>4</td><td>10</td><td>20</td><td>5</td><td>15/25 = 3/5</td><td>20/25 = 4/5</td><td>25/20 = 5/4</td><td>9/25+16/25 = 1</td></tr>
<tr><td>1/4</td><td>10</td><td>5</td><td>20</td><td>−3/5</td><td>4/5</td><td>5/4</td><td>9/25+16/25 = 1</td></tr>
<tr><td>2</td><td>10</td><td>10√2</td><td>5√2</td><td>1/3</td><td>2√2/3</td><td>3√2/4</td><td>1/9+8/9 = 1</td></tr></table>
<p class="small">Bei u=4 ist √(f₊·f₋)=√100=10=f₀; die Schwester-Theoreme <code>sqrt_fPlus_fMinus</code> und
<code>dRec_eq_div</code> machen diese Vereinfachung im Modul allgemein. Das u=2-Beispiel zeigt: β und D können
rational bzw. einfach wurzelartig sein, obwohl die Frequenzen irrational sind. Die Presets der Visualisierung
reproduzieren diese Zeilen exakt (rationale Arithmetik, soweit √u rational ist).</p></div></section>

<section><h2>5. Grenzfälle und Gegenbeispiele</h2><div class="grid">
<div class="panel"><h3>Grenzfälle</h3><ul>
<li><code>u=1</code> (f₊=f₋): (β,D)=(0,1), γ=1 — der ruhende Fall liegt auf dem Kreis.</li>
<li><code>u→∞</code>: β→1 von unten, D→0 von oben; <code>u→0⁺</code>: β→−1 von oben, D→0.</li>
<li>Endliche positive Frequenzen erreichen (±1,0) <strong>nicht</strong>; die Grenzpunkte sind nur asymptotisch.</li>
<li>Die Identität ist eine Aussage über den oberen Halbkreis: D&gt;0 folgt aus den Positivitätshypothesen (Schwester-Theorem <code>dRec_pos</code>).</li></ul></div>
<div class="panel"><h3>Gegenbeispiele bei verletzten Voraussetzungen</h3><ul>
<li><code>f₊=2, f₋=−1</code> (verletzt <code>hfMinus</code>): Nenner 1, aber Lean setzt <code>Real.sqrt(−2)=0</code>;
damit β=3, D=0 und β²+D²=9≠1. Die Positivität ist also tragend, nicht dekorativ.</li>
<li><code>f₊=1, f₋=−1</code>: Nenner 0; Lean definiert Division durch 0 als 0, also β=D=0 und die Summe 0≠1.</li>
<li>Diese Gegenbeispiele liegen außerhalb des Theoremtyps (die Struktur verlangt Positivität); sie zeigen,
warum die Voraussetzungen im Beweis wirklich gebraucht werden.</li></ul></div></div></section>

<section><h2>6. Tatsächliche formale Abhängigkeiten, Axiome und Prüfbelege</h2><div class="panel">
<p><strong>Direkte Importabhängigkeit:</strong> <a href="https://github.com/error-wtf/beweise/blob/{COMMIT}/{DEP_REL}">DiscreteSagnacTicks.lean</a>
(SHA-256 <code>{DEP_SHA}</code>), die ihrerseits nur Mathlib importiert. Der Kernel-Record listet
<strong>typeDeps</strong> (Konstanten im Theoremtyp) und <strong>proofDeps</strong> (Konstanten im Beweis term) getrennt;
die syntaktischen Domain-<code>deps</code> des Atlas werden nicht als formale Beweisabhängigkeiten ausgegeben.</p>
<details><summary>typeDeps ({len(rec["typeDeps"])} Einträge, vollständig)</summary><ul>{type_deps}</ul></details>
<details><summary>proofDeps ({len(rec["proofDeps"])} Einträge, vollständig)</summary><ul>{proof_deps}</ul></details>
<p><strong>Axiome des Ziels:</strong> genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code> —
deckungsgleich mit der Whitelist. Die Ziel-voran-Axiomprobe deckt alle 41 Theoreme/Lemmata des Moduls ab
(41/41, kein <code>sorryAx</code>). <strong>Prüfbelege:</strong>
<a href="../{EV}/run1/compile.log">Compile</a> ·
<a href="../{EV}/run1/kernel-export.raw.log">Kernel-Export roh</a> ·
<a href="../{EV}/run1/axiom-probe.log">Axiomprobe</a> ·
<a href="../{EV}/run1/target.jsonl">Zielrecord</a> ·
<a href="../{EV}/receipt.json">Receipt</a> ·
<a href="../{EV}/reproduction-inputs.json">Fixed Inputs</a>.
Zwei unabhängige Reproduktionsläufe erzeugten byte-identische Artefakte und identische Olean-Hashes.
<strong>Nicht behauptet:</strong> ein unabhängiger Nanoda-Replay, eine externe Drittprüfung oder ein
Gesamt-Repository-Build.</p></div></section>

<section><h2>7. Vollständiger Original-Lean-Code (byte-exakt)</h2><div class="panel">
<p class="small">Gesamte Datei <code>DynamicReciprocalFrequencyReconstruction.lean</code>, {len(source.encode("utf-8"))} Bytes,
SHA-256 <code>{SOURCE_SHA}</code>, Stand Commit <code>0bf3722</code>. Das Theorem steht in Zeilen 103–109.</p>
<details><summary>Gesamte Quelle anzeigen</summary><pre>{source_html}</pre></details></div></section>

<section><h2>8. Wissenschaftliche Bedeutung, Gültigkeitsgrenzen und Historie</h2><div class="panel">
<p>Die Identität β²+D²=1 ist die Frequenzform der Einheitskreis-Parametrisierung: Sie ist das diskrete
Gegenstück zu <code>SSZ.V27.tick_unit_circle</code> (Tick-Anzahlen statt Frequenzen) und liefert die
geometrische Grundlage für die Schwester-Resultate <code>one_le_gammaRec</code> (γ≥1 via AM-GM) und
<code>dRec_eq_inv_gammaRec</code> (D=1/γ). Zusammen mit <code>betaRec_mem_Ioo</code> (−1&lt;β&lt;1) beschreibt sie
den gesamten erreichbaren Parameterbereich.</p>
<p><strong>Gültigkeitsgrenzen:</strong> Die reziproke Doppler-Beziehung f₊·f₋=f₀² ist eine Hypothese der Struktur,
keine hergeleitete Physik. Aus diesem Theorem folgt keine unabhängige physikalische Uhrenselektion, keine
Aussage über Messanordnungen (Synchronisation, Signalrichtung, Signallaufzeit) und keine empirische
Bestätigung. Beschleunigungsrekonstruktion, Eigenzeitintegral und Konvergenz der diskreten Approximation
sind nicht Gegenstand dieses Theorems.</p>
<p><strong>Quellenrevision und Historie:</strong> Das Theorem wurde in Commit <code>e033990</code> („algebraischer Kern",
28/28 Sätze) eingeführt; der Modul wurde in <code>2dc7467</code> um die Dynamik (41/41) erweitert. Die aktuelle
Fassung am HEAD <code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code> hat Quell-SHA-256
<code>{SOURCE_SHA}</code>. Ältere kuratierte Fassungen dieser Deklaration existieren nicht; dieser Datensatz ist
die erste individuelle Kuration.</p></div></section>

<section><h2>9. English version</h2><div class="panel">
<h3>Statement</h3>
<p>For any <code>RecipDoppler</code> structure <code>R</code> — positive reals <code>fPlus</code>, <code>fMinus</code>,
<code>f0</code> with <code>fPlus·fMinus = f0²</code> — the reconstructed parameters
<code>β = (f₊−f₋)/(f₊+f₋)</code> and <code>D = 2√(f₊·f₋)/(f₊+f₋)</code> satisfy <strong>β² + D² = 1</strong>.
Only <code>hfPlus</code>, <code>hfMinus</code> and <code>fSum_pos</code> are used by this particular proof;
<code>hf0</code> and the product identity are structural hypotheses used by sibling theorems.</p>
<h3>Derivation (matching the actual Lean tactics)</h3>
<ol>
<li><code>unfold betaRec dRec</code>: goal ((f₊−f₋)/(f₊+f₋))² + (2√(f₊f₋)/(f₊+f₋))² = 1.</li>
<li><code>div_pow</code> twice and <code>← add_div</code>: single fraction with denominator (f₊+f₋)².</li>
<li><code>mul_pow</code> and <code>Real.sq_sqrt</code> (justified by <code>mul_pos R.hfPlus R.hfMinus</code>):
numerator becomes (f₊−f₋)² + 4·f₊·f₋.</li>
<li><code>div_eq_one_iff_eq</code> with <code>pow_ne_zero 2 (ne_of_gt (fSum_pos R))</code>:
goal (f₊−f₋)² + 4f₊f₋ = (f₊+f₋)².</li>
<li><code>ring</code>: both sides normalize to f₊²+2f₊f₋+f₋². ∎</li></ol>
<h3>Examples and limits</h3>
<p>u=f₊/f₋=4, f₀=10 gives f₊=20, f₋=5, β=3/5, D=4/5, γ=5/4 and 9/25+16/25=1. u=1 gives (β,D)=(0,1).
As u→∞ or u→0⁺, (β,D) approaches (±1,0) without ever reaching it for finite positive frequencies.
Violating positivity breaks the identity (e.g. f₊=2, f₋=−1 yields β²+D²=9 because Lean defines
<code>Real.sqrt</code> of a negative number as 0), which shows the hypotheses are load-bearing.</p>
<h3>Scope</h3>
<p>The reciprocal Doppler relation is an assumption of the structure, not a physical derivation. The theorem
proves an exact algebraic identity inside the formal context; it does not select a physical clock, does not
validate a measurement setup and claims no empirical confirmation. Formal evidence: fresh compile with
<code>-DwarningAsError=true</code>, trustLevel-0 kernel export, target-first axiom probe over all 41 module
theorems (only <code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code>, no <code>sorryAx</code>),
and two byte-identical independent reproduction runs. No independent Nanoda replay or external third-party
review is claimed.</p></div></section>
</main><script>
(function(){{
var logu=document.getElementById('logu'),f0el=document.getElementById('f0');
var presets={{'0':0,'1':Math.log2(2),'2':2,'-1':-1,'-2':-2}};
function gcd(a,b){{a=Math.abs(a);b=Math.abs(b);while(b){{var t=a%b;a=b;b=t;}}return a||1;}}
function perfectSquareRoot(x){{if(x<0)return null;var r=Math.round(Math.sqrt(x));return r*r===x?r:null;}}
function rationalSqrt(u){{
  /* exact sqrt when u = p/q with p,q perfect squares (dyadic presets) */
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
  var beta=(fPlus-fMinus)/(fPlus+fMinus),d=2*Math.sqrt(fPlus*fMinus)/(fPlus+fMinus);
  var gamma=(fPlus+fMinus)/(2*Math.sqrt(fPlus*fMinus));
  var residual=beta*beta+d*d-1;
  var x=270+200*beta,y=360-200*d;
  var p=document.getElementById('point');p.setAttribute('cx',x);p.setAttribute('cy',y);
  document.getElementById('point-label').setAttribute('x',Number(x)+12);
  document.getElementById('point-label').setAttribute('y',Number(y)-10);
  document.getElementById('beta-line').setAttribute('x2',x);document.getElementById('beta-line').setAttribute('y2',360);
  document.getElementById('d-line').setAttribute('x2',x);document.getElementById('d-line').setAttribute('y2',y);
  var lines=['u=f₊/f₋='+u.toFixed(6)+',  f₀='+f0.toFixed(2)+' Hz',
    'f₊='+fPlus.toFixed(9)+',  f₋='+fMinus.toFixed(9),
    'f₊·f₋='+(fPlus*fMinus).toFixed(9)+',  f₀²='+(f0*f0).toFixed(9)+',  Differenz='+(fPlus*fMinus-f0*f0).toExponential(3),
    'β='+beta.toFixed(9)+',  D='+d.toFixed(9)+',  γ='+gamma.toFixed(9),
    'β²+D²='+(beta*beta+d*d).toFixed(12)+',  Residuum β²+D²−1='+residual.toExponential(3)];
  var rs=rationalSqrt(u);
  if(rs&&Math.abs((rs.n*rs.n)/(rs.d*rs.d)-u)>1e-9)rs=null; /* verify exact sqrt candidate */
  if(rs&&Math.abs(f0-Math.round(f0))<1e-12){{
    var F0=Math.round(f0);
    /* fPlus = F0*rs.n/rs.d, fMinus = F0*rs.d/rs.n as exact rationals */
    var fpN=F0*rs.n,fpD=rs.d,fmN=F0*rs.d,fmD=rs.n;
    var sumN=fpN*fmD+fmN*fpD,sumD=fpD*fmD;
    var diffN=fpN*fmD-fmN*fpD;
    var betaN=diffN,betaD=sumN;
    /* D = 2*f0/(fPlus+fMinus) because sqrt(fPlus*fMinus)=f0 exactly here */
    var dN=2*F0*sumD,dD=sumN;
    var gN=sumN,gD=2*F0*sumD;
    lines.push('exakt: f₊='+frac(fpN,fpD)+', f₋='+frac(fmN,fmD)+', β='+frac(betaN,betaD)+
      ', D='+frac(dN,dD)+', γ='+frac(gN,gD));
    var b2N=betaN*betaN,b2D=betaD*betaD,d2N=dN*dN,d2D=dD*dD;
    var sN=b2N*d2D+d2N*b2D,sD=b2D*d2D;
    lines.push('exakt: β²+D²='+frac(sN,sD));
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
