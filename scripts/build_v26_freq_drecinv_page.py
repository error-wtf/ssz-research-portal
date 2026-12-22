#!/usr/bin/env python3
"""Build the individual proof page for drec_eq_inv_gammarec-055236f1fb.

Injects the byte-exact Lean source and the genuine trustLevel-0 kernel record
into the authored D = 1/gamma page.  Fails closed on any hash mismatch.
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
PIN = ROOT / "data/proof-atlas/kernel-exports/ssz_v26_freq_drec_eq_inv_gammarec.jsonl"
OUT = ROOT / "proofs/ssz-v26-freq-drec-eq-inv-gammarec.html"
EV = "data/proof-atlas/evidence/v26_freq_drecinv_b64ceaa0_0bf3722"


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
    assert rec["name"] == "SSZ.V26.Freq.dRec_eq_inv_gammaRec"
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    type_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["proofDeps"])
    elaborated = html.escape(rec["elaboratedType"])
    source_html = html.escape(source)
    github = f"https://github.com/error-wtf/beweise/blob/{COMMIT}/{SOURCE_REL}"

    page = f"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico">
<title>dRec_eq_inv_gammaRec – interaktiver Reziprozitätsbeweis (D = 1/γ)</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html">Proof Atlas</a> · <a href="../index.html">Portal-Übersicht</a> · <a href="ssz-v26-freq-one-le-gammarec.html">γ ≥ 1</a> · <a href="ssz-v26-freq-betarec-sq-add-drec-sq.html">β²+D²=1</a></nav>
<header id="theorem-detail"><span class="badge">KERNEL_AUDITED · UNBEDINGT IM FORMALEN KONTEXT</span>
<h1><code>SSZ.V26.Freq.dRec_eq_inv_gammaRec</code></h1>
<p class="muted">Eigene Beweisseite · beweise@<code>0bf3722</code> · DynamicReciprocalFrequencyReconstruction.lean:98–100<br>
Quell-SHA-256: <code>{SOURCE_SHA}</code></p>
<p><a href="{github}#L98-L100">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_drec_eq_inv_gammarec.jsonl">Kernel-Export (Pin)</a> · <a href="../{EV}/receipt.json">Prüf-Receipt</a> · <a href="../{EV}/run1/reproduction.json">Reproduktion Lauf 1</a> · <a href="../{EV}/run2/reproduction.json">Lauf 2</a></p></header>

<section class="panel"><h2>1. Exakte Aussage, Voraussetzungen und Definitionen</h2>
<pre>theorem dRec_eq_inv_gammaRec : dRec R = 1 / gammaRec R := by
  rw [gammaRec_eq_div R, dRec_eq_div R]
  field_simp [ne_of_gt (fSum_pos R), ne_of_gt R.hf0]</pre>
<p class="formula">Behauptung: D = 1/γ &nbsp; mit &nbsp; D = 2√(f₊·f₋)/(f₊+f₋), &nbsp; γ = (f₊+f₋)/(2√(f₊·f₋)).</p>
<p>Die Struktur <code>RecipDoppler</code> (Zeilen 35–42) liefert <code>0 &lt; fPlus</code>,
<code>0 &lt; fMinus</code>, <code>0 &lt; f0</code> und <code>fPlus * fMinus = f0 ^ 2</code>.
Verwendete Definitionen und Schwester-Theoreme: <code>dRec</code> (Zeile 53),
<code>gammaRec</code> (Zeile 50), <code>gammaRec_eq_div</code> (Zeile 80),
<code>dRec_eq_div</code> (Zeile 85), <code>fSum_pos</code> (Zeile 58).</p>
<p><strong>Abhängigkeiten dieses Beweises (ehrlich abgegrenzt, maschinell über die
Pin-proofDeps geprüft):</strong> Direkt enthalten sind <code>hf0</code>, <code>fSum_pos</code>,
<code>gammaRec_eq_div</code> und <code>dRec_eq_div</code>. <code>hfPlus</code>,
<code>hfMinus</code>, <code>hprod</code> und <code>sqrt_fPlus_fMinus</code> sind
<strong>keine</strong> direkten proofDeps; die Produktidentität f₊·f₋ = f₀² geht
<strong>transitiv</strong> über die beiden Rewrite-Theoreme ein (deren Beweise
<code>sqrt_fPlus_fMinus</code> verwenden, das seinerseits <code>R.hprod</code> benutzt).
Damit unterscheidet sich die Abhängigkeitenlage von beiden Schwester-Einheiten:
<a href="ssz-v26-freq-betarec-sq-add-drec-sq.html">β²+D²=1</a> nutzt nur
<code>hfPlus</code>/<code>hfMinus</code>/<code>fSum_pos</code>,
<a href="ssz-v26-freq-one-le-gammarec.html">1≤γ</a> nutzt <code>hf0</code> direkt und
<code>fSum_pos</code> nicht. Die Doppler-Beziehung bleibt eine
<strong>angenommene Strukturhypothese</strong>, keine aus der Physik abgeleitete Aussage.</p>
<h3>Elaborierter Typ (Kernel-Export, trustLevel 0)</h3>
<pre>{elaborated}</pre>
<table><tr><th>Prüfung</th><th>Evidenz</th></tr>
<tr><td>Frischer Compile</td><td>Zielmodul + direkte Importabhängigkeit, <code>-DwarningAsError=true</code>, Exit 0, <a href="../{EV}/run1/compile.log">compile.log</a> (endet <code>ENDE 0</code>)</td></tr>
<tr><td>Kernel/Typ</td><td>Elaborierter Typ, typeDeps/proofDeps und Axiome im <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_drec_eq_inv_gammarec.jsonl">Pin-Record</a>; Erzeugung durch <code>scripts/export_kernel_deps.lean</code> mit trustLevel 0</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; Ziel-voran-Probe über alle 41 Theoreme/Lemmata des Moduls, 41/41 abgedeckt, kein <code>sorryAx</code>: <a href="../{EV}/run1/axiom-probe.log">axiom-probe.log</a></td></tr>
<tr><td>Reproduktion</td><td>Zwei unabhängige Invocationen von <a href="../scripts/reproduce_v26_freq_drecinv_unit.py">reproduce_v26_freq_drecinv_unit.py</a>: alle fünf Textartefakte byte-identisch, beide Olean-Hashes identisch, Zielrecord deep-JSON-gleich mit dem Pin</td></tr>
<tr><td>Mathematischer Review</td><td><span class="ok">Herleitung unabhängig geprüft</span>; <a href="../data/proof-atlas/review/v26-freq-drecinv.md">Review mit Schema-2-Integritätsaudit</a> und <a href="../data/proof-atlas/review/v26-freq-drecinv-principles.csv">achtzeiligem Goldset</a></td></tr></table></section>

<section id="visualization"><h2>2. Interaktive Veranschaulichung: die Hyperbel γ·D = 1</h2><div class="panel">
<p>Mit <span class="formula">u = f₊/f₋ &gt; 0</span> und <span class="formula">f₊ = f₀·√u, f₋ = f₀/√u</span> gilt
<span class="formula">γ = (u+1)/(2√u)</span> und <span class="formula">D = 2√u/(u+1) = 1/γ</span>.
Der Punkt (γ, D) liegt daher auf der Hyperbel <span class="formula">γ·D = 1</span> — die Kurve ist
gezeichnet, der Punkt wird aus den Frequenzen berechnet, und das Produkt γ·D wird live
nachgerechnet (Residuum γ·D−1), nicht aus der Behauptung übernommen.</p>
<div class="controls">
<label>log₂(u) <input id="logu" type="range" min="-4" max="4" step="0.05" value="2"></label>
<label>f₀ <input id="f0" type="range" min="1" max="20" step="0.5" value="10"> Hz</label>
</div>
<div class="controls">
<button data-preset="0">u=1</button><button data-preset="1">u=2</button><button data-preset="2">u=4</button>
<button data-preset="-1">u=1/2</button><button data-preset="-2">u=1/4</button>
<span class="small muted">u und 1/u vertauschen f₊/f₋; γ und D bleiben dabei unverändert.</span>
</div>
<svg viewBox="0 0 520 400" role="img" aria-label="Punkt (gamma,D) auf der Hyperbel gamma mal D gleich 1">
<line x1="70" y1="340" x2="490" y2="340" stroke="#8ea4c7"/>
<line x1="70" y1="360" x2="70" y2="40" stroke="#8ea4c7"/>
<text x="480" y="358" class="label">γ</text><text x="76" y="52" class="label">D</text>
<text x="62" y="358" class="label">1</text><text x="46" y="86" class="label">1</text>
<path id="hyperbola" d="" fill="none" stroke="#ffcc66" stroke-width="3"/>
<line id="gamma-line" x1="70" y1="340" x2="70" y2="340" stroke="#78dce8" stroke-width="2"/>
<line id="d-line" x1="70" y1="340" x2="70" y2="340" stroke="#7ee2a8" stroke-width="2"/>
<circle id="point" cx="70" cy="86" r="9" fill="#ff7b72"/>
<text id="point-label" x="80" y="80" class="label">(γ,D)</text>
</svg>
<pre id="calc" class="viz-output"></pre>
<p class="small">Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: γ in dividierter Form</span></p>
</div></section>

<section id="proof-player" class="proof-player"><h2>3. Herleitung mit Proof Player (4 Schritte)</h2><div class="panel">
<p class="small muted"><strong>Ehrlichkeitsvermerk:</strong> Der Lean-Beweis besteht aus genau zwei
Taktiken (<code>rw</code> und <code>field_simp</code>). Der Player bildet diese tatsächliche
Taktikfolge ab und bläht keine formalen Zwischenschritte künstlich auf; die eigentliche
Rechenarbeit steckt in den beiden zitierten Schwester-Theoremen und in
<code>field_simp</code>. Schritt 1 und 2 stehen im Original in <em>einer</em>
<code>rw</code>-Zeile und werden hier nur didaktisch getrennt.</p>
<div class="controls"><button id="prev">◀ Zurück</button><button id="next">Weiter ▶</button><button id="play">Automatisch ▶</button><button id="reset">↺ Neustart</button><button id="fullscreen">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="3" value="0" style="width:100%" aria-label="Beweisschritt">
<article class="step" data-formula="Schritt 1: 1/γ = 1/((f₊+f₋)/(2·f₀))"><h3>1. Die rechte Seite in dividierter Form (γ)</h3>
<p class="formula">Ziel nach dem ersten Rewrite: D = 1 / ((f₊+f₋)/(2·f₀))</p>
<p><code>gammaRec_eq_div R</code> (Zeile 80) formt γ zu (f₊+f₋)/(2·f₀) um; sein Beweis benutzt
<code>sqrt_fPlus_fMinus</code> und damit transitiv die Produktidentität. Die Visualisierung
zeigt γ als x-Koordinate des Hyperbelpunkts.</p>
<pre>rw [gammaRec_eq_div R, dRec_eq_div R]  -- erster Rewrite</pre></article>
<article class="step" data-formula="Schritt 2: D = 2·f₀/(f₊+f₋)"><h3>2. Die linke Seite in dividierter Form (D)</h3>
<p class="formula">Ziel: 2·f₀/(f₊+f₋) = 1 / ((f₊+f₋)/(2·f₀))</p>
<p><code>dRec_eq_div R</code> (Zeile 85) formt D zu 2·f₀/(f₊+f₋) um (ebenfalls über
<code>sqrt_fPlus_fMinus</code>). Beide Seiten sind jetzt Brüche über denselben Größen;
D erscheint als y-Koordinate des Hyperbelpunkts.</p>
<pre>rw [gammaRec_eq_div R, dRec_eq_div R]  -- zweiter Rewrite</pre></article>
<article class="step" data-formula="Schritt 3: Nenner ungleich null (f₊+f₋ ≠ 0 und 2·f₀ ≠ 0)"><h3>3. Die Nenner-Bedingungen bereitstellen</h3>
<p class="formula">fSum_pos R : 0 &lt; f₊+f₋ &nbsp;·&nbsp; R.hf0 : 0 &lt; f₀</p>
<p><code>field_simp</code> darf nur mit ungleich null Nennern kürzen. Die beiden Hypothesen
<code>ne_of_gt (fSum_pos R)</code> und <code>ne_of_gt R.hf0</code> liefern genau das:
f₊+f₋ ≠ 0 und 2·f₀ ≠ 0. Hier gehen <code>fSum_pos</code> und <code>hf0</code> direkt in
den Beweis ein (in den Pin-proofDeps enthalten).</p>
<pre>field_simp [ne_of_gt (fSum_pos R), ne_of_gt R.hf0]  -- Hypothesen</pre></article>
<article class="step" data-formula="Schritt 4: field_simp kürzt — beide Seiten 2·f₀/(f₊+f₋)"><h3>4. Kürzen und Ringnormalform schließen den Beweis</h3>
<p class="formula">2·f₀/(f₊+f₋) = (2·f₀)/(f₊+f₋) &nbsp;∎</p>
<p><code>field_simp</code> multipliziert mit den Nennern, kürzt gemeinsame Faktoren und
normalisiert ringförmig; übrig bleibt eine identische Gleichung. Damit ist D = 1/γ bewiesen —
der Punkt (γ, D) liegt für jede zulässige Frequenzwahl exakt auf der Hyperbel γ·D = 1.</p>
<pre>field_simp [ne_of_gt (fSum_pos R), ne_of_gt R.hf0]  -- schließt das Ziel</pre></article>
</div></section>

<section><h2>4. Berechenbare Beispiele (exakt)</h2><div class="panel">
<table><tr><th>u = f₊/f₋</th><th>f₀</th><th>f₊</th><th>f₋</th><th>γ</th><th>D</th><th>γ·D</th></tr>
<tr><td>1</td><td>10</td><td>10</td><td>10</td><td>1</td><td>1</td><td>1</td></tr>
<tr><td>4</td><td>10</td><td>20</td><td>5</td><td>5/4</td><td>4/5</td><td>(5/4)·(4/5) = 1</td></tr>
<tr><td>1/4</td><td>10</td><td>5</td><td>20</td><td>5/4</td><td>4/5</td><td>1</td></tr>
<tr><td>2</td><td>10</td><td>10√2</td><td>5√2</td><td>3√2/4</td><td>2√2/3</td><td>(3√2/4)·(2√2/3) = 12/12 = 1</td></tr></table>
<p class="small">u=4 und u=1/4 liefern dasselbe Paar (γ, D) = (5/4, 4/5) — das Vertauschen der
Frequenzen ändert weder γ noch D. Das u=2-Beispiel zeigt die Identität mit irrationalen
Werten: (3√2/4)·(2√2/3) = 6·2/12 = 1. Die Presets der Visualisierung reproduzieren diese
Zeilen exakt (rationale Arithmetik, soweit √u rational ist).</p></div></section>

<section><h2>5. Grenzfälle und degenerierte Fälle (ehrliche Analyse)</h2><div class="grid">
<div class="panel"><h3>Grenzfälle</h3><ul>
<li><code>u=1</code> (f₊=f₋): γ = D = 1, der Punkt (1,1) auf der Hyperbel; zugleich der
Gleichheitsfall aus <a href="ssz-v26-freq-one-le-gammarec.html">1≤γ</a>.</li>
<li><code>u→∞</code> oder <code>u→0⁺</code>: γ→∞ und D→0, das Produkt bleibt exakt 1;
der Punkt wandert auf der Hyperbel gegen die Achsen, erreicht sie aber für endliche
positive Frequenzen nicht.</li>
<li>Mit <a href="ssz-v26-freq-betarec-sq-add-drec-sq.html">β²+D²=1</a> und 1≤γ folgt
0 &lt; D ≤ 1: der Einheitshalbkreis liegt unter der Hyperbel D = 1/γ.</li></ul></div>
<div class="panel"><h3>Degenerierte Fälle unter Lean-Semantik (keine Gegenbeispiele)</h3><ul>
<li>Leans Division ist totalisiert (x/0 = 0) und <code>Real.sqrt</code> negativer Zahlen ist 0.
Deshalb degenerieren viele Verletzungen der Voraussetzungen zu <strong>0 = 0</strong>:
Beispiel f₊=2, f₋=−1 (verletzt <code>hfMinus</code>): D = 2·0/1 = 0 und
γ = 1/(2·0) = 0, also 1/γ = 1/0 = 0 — beide Seiten 0.</li>
<li><strong>Wichtig:</strong> Das ist keine Widerlegung der Voraussetzungen, sondern eine
eigenschaft der Lean-Semantik. Für den <em>geführten Beweisweg</em> sind die Hypothesen
tragend: <code>field_simp</code> benötigt die Nenner-Bedingungen aus <code>fSum_pos</code>
und <code>hf0</code>, und die Rewrite-Theoreme setzen die Produktidentität voraus.
Ohne sie ist der dokumentierte Beweis nicht führbar.</li>
<li>Eine allgemeine aussagenlogische Unabhängigkeit der Identität von allen Hypothesen wird
hier <strong>nicht</strong> formal bewiesen und nicht behauptet.</li></ul></div></div></section>

<section><h2>6. Tatsächliche formale Abhängigkeiten, Axiome und Prüfbelege</h2><div class="panel">
<p><strong>Direkte Importabhängigkeit:</strong> <a href="https://github.com/error-wtf/beweise/blob/{COMMIT}/{DEP_REL}">DiscreteSagnacTicks.lean</a>
(SHA-256 <code>{DEP_SHA}</code>), die ihrerseits nur Mathlib importiert. Der Kernel-Record listet
<strong>typeDeps</strong> ({len(rec["typeDeps"])} Einträge) und <strong>proofDeps</strong>
({len(rec["proofDeps"])} Einträge) getrennt; die syntaktischen Domain-<code>deps</code> des Atlas
werden nicht als formale Beweisabhängigkeiten ausgegeben. Direkt enthalten sind unter anderem
<code>hf0</code>, <code>fSum_pos</code>, <code>gammaRec_eq_div</code>, <code>dRec_eq_div</code>;
<code>hfPlus</code>, <code>hfMinus</code>, <code>hprod</code> und <code>sqrt_fPlus_fMinus</code>
sind nicht direkte proofDeps (transitive Wirkung über die Rewrite-Theoreme, siehe Abschnitt 1).</p>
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
SHA-256 <code>{SOURCE_SHA}</code>, Stand Commit <code>0bf3722</code>. Das Theorem steht in Zeilen 98–100.</p>
<details><summary>Gesamte Quelle anzeigen</summary><pre>{source_html}</pre></details></div></section>

<section><h2>8. Wissenschaftliche Bedeutung, Gültigkeitsgrenzen und Historie</h2><div class="panel">
<p>D = 1/γ ist die Reziprozitäts-Verknüpfung zwischen dem Einheitskreisfaktor und dem
Lorentzfaktor: Zusammen mit <a href="ssz-v26-freq-betarec-sq-add-drec-sq.html">β²+D²=1</a>
und <a href="ssz-v26-freq-one-le-gammarec.html">1≤γ</a> ergibt sich 0 &lt; D ≤ 1 und die
geometrische Konsistenz des gesamten rekonstruierten Parameterbereichs — der Punkt (β, D)
liegt auf dem oberen Einheitshalbkreis, der Punkt (γ, D) auf der Hyperbel γ·D = 1.
Die Identität ist zugleich die algebraische Konsistenzbedingung der reziproken
Doppler-Paarung f₊·f₋ = f₀².</p>
<p><strong>Gültigkeitsgrenzen:</strong> Die reziproke Doppler-Beziehung ist eine Hypothese der
Struktur und geht hier transitiv über die Rewrite-Theoreme ein; aus diesem Theorem folgt
keine unabhängige physikalische Uhrenselektion, keine Aussage über Messanordnungen und
keine empirische Bestätigung. Die Degenerations-Analyse in Abschnitt 5 beschreibt die
Lean-Semantik, keine Physik.</p>
<p><strong>Quellenrevision und Historie:</strong> Das Theorem wurde in Commit <code>e033990</code>
(„algebraischer Kern“, 28/28 Sätze) eingeführt und ist in den Fassungen <code>e033990</code>,
<code>2dc7467</code> und am aktuellen HEAD <code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code>
<strong>byte-identisch</strong> in Zeilen 98–100 enthalten (direkt per <code>git show</code>
verglichen). Quell-SHA-256 <code>{SOURCE_SHA}</code>. Ältere kuratierte Fassungen dieser
Deklaration existieren nicht; dieser Datensatz ist die erste individuelle Kuration.</p></div></section>

<section><h2>9. English version</h2><div class="panel">
<h3>Statement</h3>
<p>For any <code>RecipDoppler</code> structure <code>R</code> — positive reals <code>fPlus</code>,
<code>fMinus</code>, <code>f0</code> with <code>fPlus·fMinus = f0²</code> — the reconstructed
parameters satisfy <strong>D = 1/γ</strong>, where <code>D = 2√(f₊·f₋)/(f₊+f₋)</code> and
<code>γ = (f₊+f₋)/(2√(f₊·f₋))</code>. Direct proof dependencies are <code>hf0</code>,
<code>fSum_pos</code>, <code>gammaRec_eq_div</code> and <code>dRec_eq_div</code>; the product
identity enters transitively through the two rewrite theorems (their proofs use
<code>sqrt_fPlus_fMinus</code>, which uses <code>R.hprod</code>). <code>hfPlus</code>,
<code>hfMinus</code> and <code>hprod</code> are not direct proof dependencies.</p>
<h3>Derivation (the actual proof is two tactics; no steps are inflated)</h3>
<ol>
<li><code>rw [gammaRec_eq_div R]</code>: right-hand side becomes 1/((f₊+f₋)/(2·f₀)).</li>
<li><code>rw [dRec_eq_div R]</code> (same <code>rw</code> line): left-hand side becomes
2·f₀/(f₊+f₋).</li>
<li>Denominator conditions: <code>fSum_pos R</code> gives 0 &lt; f₊+f₋ and <code>R.hf0</code>
gives 0 &lt; f₀, hence both denominators are nonzero.</li>
<li><code>field_simp [ne_of_gt (fSum_pos R), ne_of_gt R.hf0]</code> clears denominators and
closes the goal by ring normalization. ∎</li></ol>
<h3>Examples and limits</h3>
<p>With u=f₊/f₋ and f₀=10: u=1 gives γ=D=1; u=4 gives f₊=20, f₋=5, γ=5/4, D=4/5 and
γ·D=1; u=1/4 gives the same pair (swapping the frequencies changes neither γ nor D);
u=2 gives γ=3√2/4, D=2√2/3 and (3√2/4)·(2√2/3)=1. As u→∞ or u→0⁺, γ→∞ and D→0 while
the product stays exactly 1. Note on Lean semantics: division is totalized (x/0=0) and
<code>Real.sqrt</code> of a negative number is 0, so many hypothesis violations degenerate
to 0=0 (e.g. f₊=2, f₋=−1 gives D=0 and 1/γ=0). This is a property of Lean's semantics,
not a refutation of the hypotheses: the documented proof route via
<code>field_simp</code> and the rewrite theorems genuinely needs them. No general
independence of the statement from all hypotheses is proven or claimed.</p>
<h3>Scope</h3>
<p>The reciprocal Doppler relation is an assumption of the structure and enters transitively
via the rewrite theorems. The theorem proves an exact identity inside the formal context;
it does not select a physical clock, does not validate a measurement setup and claims no
empirical confirmation. Formal evidence: fresh compile with <code>-DwarningAsError=true</code>,
trustLevel-0 kernel export, target-first axiom probe over all 41 module theorems (only
<code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code>, no
<code>sorryAx</code>), and two byte-identical independent reproduction runs with pin
equality. No independent Nanoda replay or external third-party review is claimed.</p></div></section>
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
/* chart mapping: gamma in [1,2.5] -> x in [70,490]; D in [0.4,1.05] -> y in [340,40] */
function X(g){{return 70+(g-1)/(2.5-1)*420;}}
function Y(d){{return 340-(d-0.4)/(1.05-0.4)*300;}}
function update(){{
  var u=Math.pow(2,Number(logu.value)),f0=Number(f0el.value);
  var sq=Math.sqrt(u),fPlus=f0*sq,fMinus=f0/sq;
  var gamma=(fPlus+fMinus)/(2*Math.sqrt(fPlus*fMinus));
  var d=2*Math.sqrt(fPlus*fMinus)/(fPlus+fMinus);
  var prod=gamma*d;
  var x=X(gamma),y=Y(d);
  var p=document.getElementById('point');p.setAttribute('cx',x);p.setAttribute('cy',y);
  document.getElementById('point-label').setAttribute('x',Number(x)+12);
  document.getElementById('point-label').setAttribute('y',Number(y)-10);
  var gl=document.getElementById('gamma-line');
  gl.setAttribute('x1',x);gl.setAttribute('y1',340);gl.setAttribute('x2',x);gl.setAttribute('y2',y);
  var dl=document.getElementById('d-line');
  dl.setAttribute('x1',70);dl.setAttribute('y1',y);dl.setAttribute('x2',x);dl.setAttribute('y2',y);
  var path='';
  for(var i=0;i<=60;i++){{var g=1+(2.5-1)*i/60;var dd=1/g;
    path+=(i===0?'M':'L')+X(g).toFixed(2)+' '+Y(dd).toFixed(2)+' ';}}
  document.getElementById('hyperbola').setAttribute('d',path);
  var lines=['u=f₊/f₋='+u.toFixed(6)+',  f₀='+f0.toFixed(2)+' Hz',
    'f₊='+fPlus.toFixed(9)+',  f₋='+fMinus.toFixed(9),
    'γ=(f₊+f₋)/(2√(f₊·f₋))='+gamma.toFixed(9),
    'D=2√(f₊·f₋)/(f₊+f₋)='+d.toFixed(9),
    'γ·D='+prod.toFixed(12)+',  Residuum γ·D−1='+(prod-1).toExponential(3),
    '1/γ='+(1/gamma).toFixed(9)+'  (Differenz zu D: '+(d-1/gamma).toExponential(3)+')'];
  var rs=rationalSqrt(u);
  if(rs&&Math.abs((rs.n*rs.n)/(rs.d*rs.d)-u)>1e-9)rs=null;
  if(rs&&Math.abs(f0-Math.round(f0))<1e-12){{
    var F0=Math.round(f0);
    var fpN=F0*rs.n,fpD=rs.d,fmN=F0*rs.d,fmD=rs.n;
    var sumN=fpN*fmD+fmN*fpD,sumD=fpD*fmD;
    var dN=2*F0*sumD,dD=sumN;          /* D = 2*f0/(fPlus+fMinus) */
    var gN=sumN,gD=2*F0*sumD;          /* gamma = (fPlus+fMinus)/(2*f0) */
    lines.push('exakt: f₊='+frac(fpN,fpD)+', f₋='+frac(fmN,fmD)+', γ='+frac(gN,gD)+', D='+frac(dN,dD));
    lines.push('exakt: γ·D='+frac(dN*gN,dD*gD)+', 1/γ='+frac(gD,gN));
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
