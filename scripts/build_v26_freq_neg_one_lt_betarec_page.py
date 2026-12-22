#!/usr/bin/env python3
"""Build the individual proof page for neg_one_lt_betarec-cc139fe721.

Injects byte-exact Lean source and the genuine trustLevel-0 kernel record into
an authored upper-bound proof page. Fails closed on every pinned mismatch.
"""
from __future__ import annotations

from fractions import Fraction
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
PIN = ROOT / "data/proof-atlas/kernel-exports/ssz_v26_freq_neg_one_lt_betarec.jsonl"
OUT = ROOT / "proofs/ssz-v26-freq-neg-one-lt-betarec.html"
EV = "data/proof-atlas/evidence/v26_freq_neg_one_lt_betarec_b64ceaa0_0bf3722"
RECEIPT_SHA = "4d23cb829d64f1e7333097e6d3ef32c050bfcaf01e2613c17c6844a2ea77e751"
HISTORY_SHA = "ce98a447ce1308ad97348f55c5f526e9ec31bf1965d41bfe2a13877d1d0c7340"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    source_path = REPO / SOURCE_REL
    dep_path = REPO / DEP_REL
    assert sha(source_path) == SOURCE_SHA, "target source hash mismatch"
    assert sha(dep_path) == DEP_SHA, "dependency source hash mismatch"
    source = source_path.read_text(encoding="utf-8")
    source_lines = source.splitlines()
    assert source_lines[67:71] == [
        "theorem neg_one_lt_betaRec : -1 < betaRec R := by",
        "  unfold betaRec",
        "  rw [lt_div_iff₀ (fSum_pos R)]",
        "  linarith [R.hfPlus]",
    ], "target lines 68-71 mismatch"
    records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines()
               if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == "SSZ.V26.Freq.neg_one_lt_betaRec"
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert len(rec["typeDeps"]) == 10 and len(rec["proofDeps"]) == 162
    required = {
        "SSZ.V26.Freq.betaRec", "lt_div_iff₀", "SSZ.V26.Freq.fSum_pos",
        "SSZ.V26.Freq.RecipDoppler.hfPlus",
    }
    assert required <= set(rec["proofDeps"]), "required proofDeps missing"
    not_direct = {
        "SSZ.V26.Freq.RecipDoppler.hfMinus",
        "SSZ.V26.Freq.RecipDoppler.hf0",
        "SSZ.V26.Freq.RecipDoppler.hprod",
        "SSZ.V26.Freq.betaRec_lt_one",
        "SSZ.V26.Freq.betaRec_mem_Ioo",
    }
    assert not not_direct & set(rec["proofDeps"]), "unexpected direct target proofDep"
    receipt_path = ROOT / EV / "receipt.json"
    history_path = ROOT / EV / "history-verification.json"
    assert sha(receipt_path) == RECEIPT_SHA
    assert sha(history_path) == HISTORY_SHA
    history = json.loads(history_path.read_text(encoding="utf-8"))
    assert history["allByteIdentical"] is True
    assert history["results"][0]["blockSha256"] == "63f24cac675981d666450fbc51ae10c1e3c3838ffc31f7b1c6a54849573bb714"

    # Independent exact-arithmetic checks for every authored table row.
    def beta(u: Fraction) -> Fraction:
        return (u - 1) / (u + 1)

    def lower_distance(u: Fraction) -> Fraction:
        return beta(u) + 1

    expected = {
        Fraction(4): (Fraction(3, 5), Fraction(8, 5)),
        Fraction(2): (Fraction(1, 3), Fraction(4, 3)),
        Fraction(1): (Fraction(0), Fraction(1)),
        Fraction(1, 4): (Fraction(-3, 5), Fraction(2, 5)),
        Fraction(16): (Fraction(15, 17), Fraction(32, 17)),
        Fraction(256): (Fraction(255, 257), Fraction(512, 257)),
    }
    for u, (want_beta, want_distance) in expected.items():
        assert beta(u) == want_beta, (u, beta(u), want_beta)
        assert lower_distance(u) == want_distance == 2 * u / (u + 1)
        assert -1 < beta(u) and lower_distance(u) > 0
    assert (Fraction(-1) - Fraction(2)) / (Fraction(-1) + Fraction(2)) == -3
    assert (Fraction(1) - Fraction(-2)) / (Fraction(1) + Fraction(-2)) == -3
    assert Fraction(1) + Fraction(-1) == 0  # degenerate zero-denominator case

    type_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["proofDeps"])
    elaborated = html.escape(rec["elaboratedType"])
    source_html = html.escape(source)
    github = f"https://github.com/error-wtf/beweise/blob/{COMMIT}/{SOURCE_REL}"

    page = rf"""
<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico"><title>neg_one_lt_betaRec – interaktiver Beweis für −1 &lt; β</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html">Proof Atlas</a> · <a href="../index.html">Portal-Übersicht</a> · <a href="ssz-v26-freq-betarec-mem-ioo.html">−1&lt;β&lt;1</a> · <a href="ssz-v26-freq-betarec-lt-one.html">β&lt;1</a></nav>
<header id="theorem-detail"><span class="badge">KERNEL_AUDITED · UNBEDINGT IM FORMALEN KONTEXT</span>
<h1><code>SSZ.V26.Freq.neg_one_lt_betaRec</code></h1>
<p class="muted">Eigene Beweisseite · beweise@<code>0bf3722</code> · DynamicReciprocalFrequencyReconstruction.lean:68–71<br>Quell-SHA-256: <code>{SOURCE_SHA}</code></p>
<p><a href="{github}#L68-L71">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_neg_one_lt_betarec.jsonl">Kernel-Export (Pin)</a> · <a href="../{EV}/receipt.json">Prüf-Receipt</a> · <a href="../{EV}/run1/reproduction.json">Lauf 1</a> · <a href="../{EV}/run2/reproduction.json">Lauf 2</a> · <a href="../{EV}/history-verification.json">Historienvergleich</a></p></header>

<section class="panel"><h2>1. Exakte Aussage, Voraussetzungen und Definitionen</h2>
<pre>theorem neg_one_lt_betaRec : -1 &lt; betaRec R := by
  unfold betaRec
  rw [lt_div_iff₀ (fSum_pos R)]
  linarith [R.hfPlus]</pre>
<p class="formula">Behauptung: −1 &lt; β &nbsp; mit &nbsp; β = (f₊−f₋)/(f₊+f₋).</p>
<p><code>RecipDoppler</code> (Zeilen 35–42) liefert positive f₊, f₋, f₀ und f₊·f₋=f₀².
<code>betaRec</code> steht in Zeile 47; <code>fSum_pos</code> in Zeile 58 beweist 0&lt;f₊+f₋
aus <code>add_pos R.hfPlus R.hfMinus</code>. Für die untere Schranke ist unmittelbar
<code>R.hfPlus</code> entscheidend: Nach Multiplikation mit dem positiven Nenner bleibt
−(f₊+f₋)&lt;f₊−f₋, äquivalent zu 0&lt;2f₊.</p>
<p><strong>Abhängigkeits-Abgrenzung (Pin-geprüft):</strong> Der Zielrecord enthält
<code>betaRec</code>, <code>lt_div_iff₀</code>, <code>fSum_pos</code> und
<code>RecipDoppler.hfPlus</code> unter seinen 162 proofDeps. <code>hfMinus</code>,
<code>hf0</code>, <code>hprod</code>, <code>betaRec_lt_one</code> und
<code>betaRec_mem_Ioo</code> sind nicht direkt enthalten. hfMinus wirkt transitiv über
<code>fSum_pos</code>; obere Schranke und Intervalltheorem werden nicht vorausgesetzt.</p>
<h3>Elaborierter Typ (trustLevel 0)</h3><pre>{elaborated}</pre>
<table><tr><th>Prüfung</th><th>Evidenz</th></tr>
<tr><td>Frischer Compile</td><td>Zielmodul + direkte Importabhängigkeit, <code>-DwarningAsError=true</code>, Exit 0, <a href="../{EV}/run1/compile.log">compile.log</a> mit <code>ENDE 0</code></td></tr>
<tr><td>Kernel/Typ</td><td>10 typeDeps/162 proofDeps und Axiome im <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_neg_one_lt_betarec.jsonl">Pin</a>, trustLevel 0</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; Ziel-voran-Probe 41/41 ohne <code>sorryAx</code></td></tr>
<tr><td>Reproduktion</td><td>Zwei Invocationen von <a href="../scripts/reproduce_v26_freq_neg_one_lt_betarec_unit.py">reproduce_v26_freq_neg_one_lt_betarec_unit.py</a>: sechs Textartefakte byte-identisch, Olean-Hashes laut Reports identisch, Record deep-JSON-gleich</td></tr>
<tr><td>Review</td><td><span class="ok">Herleitung unabhängig geprüft</span>; <a href="../data/proof-atlas/review/v26-freq-neg-one-lt-betarec.md">Schema-2-Review</a> und <a href="../data/proof-atlas/review/v26-freq-neg-one-lt-betarec-principles.csv">achtzeiliges Goldset</a></td></tr></table></section>

<section id="visualization"><h2>2. Interaktive Veranschaulichung: der positive Abstand zu −1</h2><div class="panel">
<p>Mit <span class="formula">u=f₊/f₋&gt;0</span> gilt <span class="formula">β=(u−1)/(u+1)</span>
und <span class="formula">β+1=2f₊/(f₊+f₋)=2u/(u+1)&gt;0</span>. Der grüne Balken zeigt
diesen Abstand zur <strong>offenen</strong> unteren Grenze −1. Für u→0⁺ wird er beliebig
klein, für endliche positive Frequenzen aber nie null.</p>
<div class="controls"><label>log₂(u) <input id="logu" type="range" min="-8" max="4" step="0.05" value="2"></label>
<label>f₀ <input id="f0" type="range" min="1" max="20" step="0.5" value="10"> Hz</label></div>
<div class="controls"><button data-preset="0">u=1</button><button data-preset="1">u=2</button><button data-preset="2">u=4</button>
<button data-preset="4">u=16</button><button data-preset="-2">u=1/4</button><button data-preset="-8">u=1/256</button>
<span class="small muted">β und β+1 hängen nur von u ab, nicht von f₀.</span></div>
<svg viewBox="0 0 560 230" role="img" aria-label="Beta-Punkt rechts der offenen unteren Grenze minus 1 mit Abstandsbalken">
<line x1="70" y1="120" x2="510" y2="120" stroke="#8ea4c7" stroke-width="2"/>
<line id="lower-distance-line" x1="70" y1="120" x2="422" y2="120" stroke="#7ee2a8" stroke-width="9" stroke-linecap="round"/>
<line x1="290" y1="106" x2="290" y2="134" stroke="#8ea4c7"/>
<text x="58" y="154" class="label">−1</text><text x="282" y="154" class="label">0</text><text x="500" y="154" class="label">+1</text>
<circle id="lower-bound" cx="70" cy="120" r="10" fill="#111827" stroke="#ffcc66" stroke-width="3"/>
<circle cx="510" cy="120" r="6" fill="#111827" stroke="#8ea4c7" stroke-width="2"/>
<circle id="beta-point" cx="422" cy="120" r="10" fill="#ff7b72"/><text id="point-label" x="434" y="92" class="label">β</text>
<text x="70" y="42" class="label">grüner Balken = β+1 &gt; 0; −1 ist offen</text></svg>
<pre id="calc" class="viz-output"></pre>
<p class="small">Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: betaRec entfalten</span></p>
</div></section>

<section id="proof-player" class="proof-player"><h2>3. Herleitung mit Proof Player (3 Schritte)</h2><div class="panel">
<p class="small muted"><strong>Ehrlichkeitsvermerk:</strong> Der Player folgt genau den vier
Quellzeilen und erfindet keine zusätzlichen Lean-Taktiken oder Hilfstheoreme.</p>
<div class="controls"><button id="prev">◀ Zurück</button><button id="next">Weiter ▶</button><button id="play">Automatisch ▶</button><button id="reset">↺ Neustart</button><button id="fullscreen">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="2" value="0" style="width:100%" aria-label="Beweisschritt">
<article class="step" data-formula="Schritt 1: unfold betaRec – Ziel wird −1 &lt; (f₊−f₋)/(f₊+f₋)"><h3>1. Definition entfalten</h3>
<p class="formula">−1 &lt; (f₊−f₋)/(f₊+f₋)</p><p><code>unfold betaRec</code> ersetzt nur die
rekonstruierte Größe durch ihren definierenden Quotienten.</p>
<pre>theorem neg_one_lt_betaRec : -1 &lt; betaRec R := by
  unfold betaRec</pre></article>
<article class="step" data-formula="Schritt 2: rw [lt_div_iff₀ (fSum_pos R)] – Ziel wird −(f₊+f₋) &lt; f₊−f₋"><h3>2. Mit positivem Nenner umformen</h3>
<p class="formula">−(f₊+f₋) &lt; f₊−f₋</p><p><code>rw [lt_div_iff₀ (fSum_pos R)]</code>
nutzt die Nennerpositivität, um die Division in eine strikte Ungleichung ohne Quotienten
umzuschreiben.</p><pre>rw [lt_div_iff₀ (fSum_pos R)]</pre></article>
<article class="step" data-formula="Schritt 3: linarith [R.hfPlus] – aus 0 &lt; f₊ folgt die strikte Ungleichung"><h3>3. Positivität von f₊ anwenden</h3>
<p class="formula">−(f₊+f₋) &lt; f₊−f₋ &nbsp; ⇔ &nbsp; 0 &lt; 2f₊</p>
<p><code>linarith [R.hfPlus]</code> schließt die lineare Ungleichung. Äquivalent bleibt
<code>β+1=2f₊/(f₊+f₋)</code> echt positiv.</p><pre>linarith [R.hfPlus]</pre></article>
</div></section>

<section><h2>4. Berechenbare Beispiele (exakt)</h2><div class="panel">
<table><tr><th>u=f₊/f₋</th><th>f₀</th><th>f₊</th><th>f₋</th><th>β</th><th>β+1=2u/(u+1)</th></tr>
<tr><td>4</td><td>10</td><td>20</td><td>5</td><td>3/5</td><td>8/5</td></tr>
<tr><td>2</td><td>10</td><td>10√2</td><td>5√2</td><td>1/3</td><td>4/3</td></tr>
<tr><td>1</td><td>10</td><td>10</td><td>10</td><td>0</td><td>1</td></tr>
<tr><td>1/4</td><td>10</td><td>5</td><td>20</td><td>−3/5</td><td>2/5</td></tr>
<tr><td>16</td><td>10</td><td>40</td><td>5/2</td><td>15/17</td><td>32/17</td></tr>
<tr><td>256</td><td>10</td><td>160</td><td>5/8</td><td>255/257</td><td>512/257</td></tr>
<tr><td>1/256</td><td>10</td><td>5/8</td><td>160</td><td>−255/257</td><td>2/257</td></tr></table>
<p class="small">Alle Zeilen erfüllen f₊·f₋=f₀² und −1&lt;β. Die letzte Zeile zeigt den
kleinen positiven Restabstand nahe −1; kein endliches Beispiel erreicht die Grenze.</p></div></section>

<section><h2>5. Grenzfälle, Gegenbeispiele und Degeneration</h2><div class="grid">
<div class="panel"><h3>Grenzfälle im zulässigen Bereich</h3><ul>
<li><code>u=1</code>: f₊=f₋, β=0 und β+1=1.</li>
<li><code>u→0⁺</code>: β→−1 von oben und β+1=2u/(u+1)→0⁺. Für jedes endliche u&gt;0
bleiben −1&lt;β und β+1&gt;0 strikt; −1 wird nicht erreicht.</li>
<li><code>u→∞</code>: β→1 und β+1→2. Die gesonderte obere Schranke wird hier nicht
mitbewiesen.</li></ul></div>
<div class="panel"><h3>Gegenbeispiele bei verletzten Voraussetzungen</h3><ul>
<li>f₊=−1, f₋=2: Nenner 1, β=−3, also −1&lt;β falsch; <code>hfPlus</code> ist verletzt.</li>
<li>f₊=1, f₋=−2: Nenner −1, β=−3, ebenfalls falsch; <code>hfMinus</code> und die von
<code>fSum_pos</code> benötigte Nennerpositivität sind verletzt.</li>
<li>f₊=1, f₋=−1: Nenner 0. Leans totalisierte Division liefert β=0 und damit degenerativ
eine wahre untere Schranke ohne zulässige Struktur. Das beweist <strong>keine</strong>
allgemeine Hypothesenunabhängigkeit.</li></ul></div></div></section>

<section><h2>6. Tatsächliche formale Abhängigkeiten, Axiome und Prüfbelege</h2><div class="panel">
<p><strong>Direkte Importabhängigkeit:</strong> <a href="https://github.com/error-wtf/beweise/blob/{COMMIT}/{DEP_REL}">DiscreteSagnacTicks.lean</a>
(SHA-256 <code>{DEP_SHA}</code>), die nur Mathlib importiert. Der Kernel-Record trennt
<strong>typeDeps</strong> ({len(rec["typeDeps"])} Einträge) und <strong>proofDeps</strong>
({len(rec["proofDeps"])} Einträge); syntaktische Atlas-<code>deps</code> werden nicht als
formale Beweisabhängigkeiten ausgegeben.</p>
<details><summary>typeDeps ({len(rec["typeDeps"])} Einträge, vollständig)</summary><ul>{type_deps}</ul></details>
<details><summary>proofDeps ({len(rec["proofDeps"])} Einträge, vollständig)</summary><ul>{proof_deps}</ul></details>
<p><strong>Axiome:</strong> genau <code>Classical.choice</code>, <code>Quot.sound</code>,
<code>propext</code>. Ziel-voran-Probe 41/41 ohne <code>sorryAx</code>. <strong>Belege:</strong>
<a href="../{EV}/run1/compile.log">Compile</a> · <a href="../{EV}/run1/kernel-export.raw.log">Export roh</a> ·
<a href="../{EV}/run1/axiom-probe.log">Axiomprobe</a> · <a href="../{EV}/run1/target.jsonl">Zielrecord</a> ·
<a href="../{EV}/receipt.json">Receipt</a> · <a href="../{EV}/reproduction-inputs.json">Fixed Inputs</a>.
Zwei Läufe erzeugten byte-identische Artefakte und laut Reports identische Olean-Hashes.
<strong>Nicht behauptet:</strong> Nanoda-Replay, externe Drittprüfung oder Gesamt-Repository-Build.</p></div></section>

<section><h2>7. Vollständiger Original-Lean-Code (byte-exakt)</h2><div class="panel">
<p class="small">Gesamte Datei <code>DynamicReciprocalFrequencyReconstruction.lean</code>,
{len(source.encode("utf-8"))} Bytes, SHA-256 <code>{SOURCE_SHA}</code>, Commit <code>0bf3722</code>.
Das Zieltheorem steht in Zeilen 68–71; <code>fSum_pos</code> in Zeile 58 und
<code>betaRec</code> in Zeile 47.</p>
<details><summary>Gesamte Quelle anzeigen</summary><pre>{source_html}</pre></details></div></section>

<section><h2>8. Wissenschaftliche Bedeutung, Gültigkeitsgrenzen und Historie</h2><div class="panel">
<p>Die untere Schranke −1&lt;β ist eine eigenständige Komponente des zulässigen
Parameterbereichs. Sie allein beweist weder β&lt;1 noch die Intervallmitgliedschaft;
die Kombination ist auf <a href="ssz-v26-freq-betarec-mem-ioo.html">−1&lt;β&lt;1</a>
und die obere Schranke auf <a href="ssz-v26-freq-betarec-lt-one.html">β&lt;1</a>
gesondert kuratiert. Daraus folgt keine physikalische Uhrenselektion.</p>
<p><strong>Gültigkeitsgrenzen:</strong> Produktidentität und f₀ sind Strukturbestandteile,
aber keine direkten proofDeps dieses Ziels. Keine Messanordnung oder empirische Bestätigung
wird abgeleitet. Die Gegenbeispiele zeigen das Versagen außerhalb der Voraussetzungen;
der totalisierte Divisionsfall beweist keine allgemeine Unabhängigkeit.</p>
<p><strong>Historie:</strong> Zeilen 68–71 sind in <code>e033990af3ba34e1dca1d2f21a4570ee6141f190</code>,
<code>2dc7467bae070633b8525f39697ec8c4ab312c8d</code> und HEAD
<code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code> byte-identisch (123 Bytes,
Block-SHA-256 <code>63f24cac675981d666450fbc51ae10c1e3c3838ffc31f7b1c6a54849573bb714</code>),
direkt per <code>git show</code> verglichen: <a href="../{EV}/history-verification.json">history-verification.json</a>.
Keine allgemeine Versionsunabhängigkeit darüber hinaus; dies ist die erste individuelle
Kuration dieser Deklaration.</p></div></section>

<section><h2>9. English version</h2><div class="panel">
<h3>Statement and derivation</h3><p>For every <code>RecipDoppler</code> structure,
<code>β=(fPlus−fMinus)/(fPlus+fMinus)</code> satisfies <strong>−1&lt;β</strong>.
<code>unfold betaRec</code> exposes the quotient;
<code>rw [lt_div_iff₀ (fSum_pos R)]</code> transforms the goal into
<code>−(fPlus+fMinus)&lt;fPlus−fMinus</code>, and <code>linarith [R.hfPlus]</code>
closes it from <code>0&lt;fPlus</code>. Equivalently,
<code>β+1=2·fPlus/(fPlus+fMinus)=2u/(u+1)&gt;0</code> for <code>u=fPlus/fMinus&gt;0</code>.</p>
<h3>Examples, counterexamples and limits</h3><p>u=4 gives β=3/5 and β+1=8/5; u=1 gives
β=0 and distance 1; u=1/256 gives β=−255/257 and distance 2/257. As u→0⁺, β approaches
−1 from above without reaching it. If fPlus=−1 and fMinus=2, or fPlus=1 and fMinus=−2,
then β=−3 and the lower bound fails outside the hypotheses. Lean's totalized division at
zero denominator is only a degenerate semantic case, not general hypothesis independence.</p>
<h3>Formal scope</h3><p>The record has 10 typeDeps and 162 proofDeps and exactly the standard
axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>.
Evidence comprises a fresh warning-as-error compile, trustLevel-0 export, target-first
41/41 axiom probe without <code>sorryAx</code>, and two byte-identical reproduction runs
with pin equality. No physical clock selection, measurement validation, independent Nanoda
replay, external third-party review, or whole-repository build is claimed.</p></div></section>
</main><script>
(function(){{
var logu=document.getElementById('logu'),f0el=document.getElementById('f0');
var presets={{'0':0,'1':1,'2':2,'4':4,'-2':-2,'-8':-8}};
function gcd(a,b){{a=Math.abs(a);b=Math.abs(b);while(b){{var t=a%b;a=b;b=t;}}return a||1;}}
function frac(n,d){{var g=gcd(n,d);n/=g;d/=g;if(d<0){{n=-n;d=-d;}}return d===1?String(n):n+'/'+d;}}
function X(b){{return 70+(b+1)/2*440;}}
function exactBeta(n){{
  if(!Number.isInteger(n)||Math.abs(n)>30)return null;
  if(n>=0){{var p=Math.pow(2,n);return {{n:p-1,d:p+1}};}}
  var q=Math.pow(2,-n);return {{n:1-q,d:1+q}};
}}
function update(){{
  var u=Math.pow(2,Number(logu.value)),f0=Number(f0el.value);
  var sq=Math.sqrt(u),fPlus=f0*sq,fMinus=f0/sq;
  var betaFreq=(fPlus-fMinus)/(fPlus+fMinus),betaU=(u-1)/(u+1),delta=betaFreq-betaU;
  var distanceFreq=2*fPlus/(fPlus+fMinus),distanceU=2*u/(u+1);
  var x=X(betaFreq),p=document.getElementById('beta-point');p.setAttribute('cx',x);
  document.getElementById('point-label').setAttribute('x',Number(x)+12);
  document.getElementById('lower-distance-line').setAttribute('x2',x);
  var lines=['u=f₊/f₋='+u.toFixed(6)+',  f₀='+f0.toFixed(2)+' Hz',
    'f₊='+fPlus.toFixed(9)+',  f₋='+fMinus.toFixed(9),
    'β(Frequenzen)=(f₊−f₋)/(f₊+f₋)='+betaFreq.toFixed(9),
    'β(u)=(u−1)/(u+1)='+betaU.toFixed(9)+',  Differenz='+delta.toExponential(3),
    'β+1(Frequenzen)=2f₊/(f₊+f₋)='+distanceFreq.toFixed(9)+' > 0: '+(distanceFreq>0),
    'β+1(u)=2u/(u+1)='+distanceU.toFixed(9)+' > 0: '+(distanceU>0),
    'untere Schranke −1<β: '+(-1<betaFreq)+',  Endpunkt −1 erreicht: '+(betaFreq===-1)];
  var exact=exactBeta(Number(logu.value));
  if(exact){{var bn=exact.n,bd=exact.d;lines.push('exakt: β='+frac(bn,bd)+', β+1='+frac(bn+bd,bd));}}
  document.getElementById('calc').textContent=lines.join(String.fromCharCode(10));
}}
document.querySelectorAll('[data-preset]').forEach(function(b){{
  b.onclick=function(){{logu.value=String(presets[b.getAttribute('data-preset')]);f0el.value='10';update();}};}});
logu.oninput=update;f0el.oninput=update;
document.querySelector('.proof-player').addEventListener('proofstep',function(e){{
  document.getElementById('step-formula').textContent=e.detail.step.getAttribute('data-formula');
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
