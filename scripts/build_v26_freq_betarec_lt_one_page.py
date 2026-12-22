#!/usr/bin/env python3
"""Build the individual proof page for betarec_lt_one-02888e5f9e.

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
PIN = ROOT / "data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_lt_one.jsonl"
OUT = ROOT / "proofs/ssz-v26-freq-betarec-lt-one.html"
EV = "data/proof-atlas/evidence/v26_freq_betarec_lt_one_b64ceaa0_0bf3722"
RECEIPT_SHA = "b9ef9737fa82e67873f3b029b5674c6fe6679ea206b631c09bd536171bfaf6b1"
HISTORY_SHA = "ee6bae8c0e41ae665bf849fcb7da14b99e6186d2c1a7f8bfd1a38259f6d93607"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    source_path = REPO / SOURCE_REL
    dep_path = REPO / DEP_REL
    assert sha(source_path) == SOURCE_SHA, "target source hash mismatch"
    assert sha(dep_path) == DEP_SHA, "dependency source hash mismatch"
    source = source_path.read_text(encoding="utf-8")
    source_lines = source.splitlines()
    assert source_lines[63:66] == [
        "theorem betaRec_lt_one : betaRec R < 1 := by",
        "  unfold betaRec",
        "  exact (div_lt_one (fSum_pos R)).mpr (by linarith [R.hfMinus])",
    ], "target lines 64-66 mismatch"
    records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines()
               if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == "SSZ.V26.Freq.betaRec_lt_one"
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert len(rec["typeDeps"]) == 8 and len(rec["proofDeps"]) == 157
    required = {
        "SSZ.V26.Freq.betaRec", "div_lt_one", "SSZ.V26.Freq.fSum_pos",
        "SSZ.V26.Freq.RecipDoppler.hfMinus",
    }
    assert required <= set(rec["proofDeps"]), "required proofDeps missing"
    not_direct = {
        "SSZ.V26.Freq.RecipDoppler.hfPlus",
        "SSZ.V26.Freq.RecipDoppler.hf0",
        "SSZ.V26.Freq.RecipDoppler.hprod",
        "SSZ.V26.Freq.neg_one_lt_betaRec",
        "SSZ.V26.Freq.betaRec_mem_Ioo",
    }
    assert not not_direct & set(rec["proofDeps"]), "unexpected direct target proofDep"
    receipt_path = ROOT / EV / "receipt.json"
    history_path = ROOT / EV / "history-verification.json"
    assert sha(receipt_path) == RECEIPT_SHA
    assert sha(history_path) == HISTORY_SHA
    history = json.loads(history_path.read_text(encoding="utf-8"))
    assert history["allByteIdentical"] is True
    assert history["results"][0]["blockSha256"] == "83c843e6481ccdc1765a82296924ad0279cbc4e15debb56e3beb4bcfeff62ca1"

    # Independent exact-arithmetic checks for every authored table row.
    def beta(u: Fraction) -> Fraction:
        return (u - 1) / (u + 1)

    def upper_distance(u: Fraction) -> Fraction:
        return 1 - beta(u)

    expected = {
        Fraction(4): (Fraction(3, 5), Fraction(2, 5)),
        Fraction(2): (Fraction(1, 3), Fraction(2, 3)),
        Fraction(1): (Fraction(0), Fraction(1)),
        Fraction(1, 4): (Fraction(-3, 5), Fraction(8, 5)),
        Fraction(16): (Fraction(15, 17), Fraction(2, 17)),
        Fraction(256): (Fraction(255, 257), Fraction(2, 257)),
    }
    for u, (want_beta, want_distance) in expected.items():
        assert beta(u) == want_beta, (u, beta(u), want_beta)
        assert upper_distance(u) == want_distance == 2 / (u + 1)
        assert beta(u) < 1 and upper_distance(u) > 0
    assert (Fraction(2) - Fraction(-1)) / (Fraction(2) + Fraction(-1)) == 3
    assert (Fraction(-2) - Fraction(1)) / (Fraction(-2) + Fraction(1)) == 3
    assert Fraction(1) + Fraction(-1) == 0  # degenerate zero-denominator case

    type_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["proofDeps"])
    elaborated = html.escape(rec["elaboratedType"])
    source_html = html.escape(source)
    github = f"https://github.com/error-wtf/beweise/blob/{COMMIT}/{SOURCE_REL}"

    page = rf"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico">
<title>betaRec_lt_one – interaktiver Beweis für β &lt; 1</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html">Proof Atlas</a> · <a href="../index.html">Portal-Übersicht</a> · <a href="ssz-v26-freq-betarec-mem-ioo.html">−1&lt;β&lt;1</a> · <a href="ssz-v26-freq-betarec-sq-add-drec-sq.html">β²+D²=1</a></nav>
<header id="theorem-detail"><span class="badge">KERNEL_AUDITED · UNBEDINGT IM FORMALEN KONTEXT</span>
<h1><code>SSZ.V26.Freq.betaRec_lt_one</code></h1>
<p class="muted">Eigene Beweisseite · beweise@<code>0bf3722</code> · DynamicReciprocalFrequencyReconstruction.lean:64–66<br>
Quell-SHA-256: <code>{SOURCE_SHA}</code></p>
<p><a href="{github}#L64-L66">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_lt_one.jsonl">Kernel-Export (Pin)</a> · <a href="../{EV}/receipt.json">Prüf-Receipt</a> · <a href="../{EV}/run1/reproduction.json">Reproduktion Lauf 1</a> · <a href="../{EV}/run2/reproduction.json">Lauf 2</a> · <a href="../{EV}/history-verification.json">Historienvergleich</a></p></header>

<section class="panel"><h2>1. Exakte Aussage, Voraussetzungen und Definitionen</h2>
<pre>theorem betaRec_lt_one : betaRec R &lt; 1 := by
  unfold betaRec
  exact (div_lt_one (fSum_pos R)).mpr (by linarith [R.hfMinus])</pre>
<p class="formula">Behauptung: β &lt; 1 &nbsp; mit &nbsp; β = (f₊−f₋)/(f₊+f₋).</p>
<p>Die Struktur <code>RecipDoppler</code> (Zeilen 35–42) liefert <code>0 &lt; fPlus</code>,
<code>0 &lt; fMinus</code>, <code>0 &lt; f0</code> und <code>fPlus * fMinus = f0 ^ 2</code>.
<code>betaRec</code> steht in Zeile 47; <code>fSum_pos</code> in Zeile 58 beweist
<code>0 &lt; f₊+f₋</code> aus <code>add_pos R.hfPlus R.hfMinus</code>. Für die obere Schranke
ist unmittelbar <code>R.hfMinus</code> entscheidend: Der Zählerabstand zur Nennerschranke
ist gerade <code>2·f₋</code>.</p>
<p><strong>Abhängigkeits-Abgrenzung (maschinell über den Pin geprüft):</strong> Der Zielrecord
enthält <code>betaRec</code>, <code>div_lt_one</code>, <code>fSum_pos</code> und
<code>RecipDoppler.hfMinus</code> unter seinen 157 proofDeps. <code>hfPlus</code>,
<code>hf0</code>, <code>hprod</code>, <code>neg_one_lt_betaRec</code> und
<code>betaRec_mem_Ioo</code> sind <strong>keine direkten</strong> proofDeps. Die Positivität
von f₊ wirkt transitiv über <code>fSum_pos</code>; die untere Schranke und das
Intervalltheorem werden nicht vorausgesetzt. Das ist keine Zirkularität und keine
Behauptung, die übrigen Strukturfelder seien bedeutungslos.</p>
<h3>Elaborierter Typ (Kernel-Export, trustLevel 0)</h3>
<pre>{elaborated}</pre>
<table><tr><th>Prüfung</th><th>Evidenz</th></tr>
<tr><td>Frischer Compile</td><td>Zielmodul + direkte Importabhängigkeit, <code>-DwarningAsError=true</code>, Exit 0, <a href="../{EV}/run1/compile.log">compile.log</a> (endet <code>ENDE 0</code>)</td></tr>
<tr><td>Kernel/Typ</td><td>Elaborierter Typ, 8 typeDeps/157 proofDeps und Axiome im <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_lt_one.jsonl">Pin-Record</a>; Erzeugung mit trustLevel 0</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; Ziel-voran-Probe 41/41 ohne <code>sorryAx</code>: <a href="../{EV}/run1/axiom-probe.log">axiom-probe.log</a></td></tr>
<tr><td>Reproduktion</td><td>Zwei unabhängige Invocationen von <a href="../scripts/reproduce_v26_freq_betarec_lt_one_unit.py">reproduce_v26_freq_betarec_lt_one_unit.py</a>: sechs Textartefakte einschließlich AxiomProbe.lean byte-identisch, beide Olean-Hashes identisch, Zielrecord deep-JSON-gleich mit dem Pin</td></tr>
<tr><td>Mathematischer Review</td><td><span class="ok">Herleitung unabhängig geprüft</span>; <a href="../data/proof-atlas/review/v26-freq-betarec-lt-one.md">Review mit Schema-2-Integritätsaudit</a> und <a href="../data/proof-atlas/review/v26-freq-betarec-lt-one-principles.csv">achtzeiligem Goldset</a></td></tr></table></section>

<section id="visualization"><h2>2. Interaktive Veranschaulichung: der positive Abstand zu +1</h2><div class="panel">
<p>Mit <span class="formula">u = f₊/f₋ &gt; 0</span> folgt
<span class="formula">β = (u−1)/(u+1)</span> und damit die für diesen Beweis zentrale Identität
<span class="formula">1−β = 2f₋/(f₊+f₋) = 2/(u+1) &gt; 0</span>. Die Seite rechnet beide
Darstellungen unabhängig aus den live eingestellten Werten nach. Der grüne Balken ist der
verbleibende Abstand zur <strong>offenen</strong> oberen Grenze +1; er kann beliebig klein,
für endliche positive Frequenzen aber nie null werden.</p>
<div class="controls">
<label>log₂(u) <input id="logu" type="range" min="-4" max="8" step="0.05" value="2"></label>
<label>f₀ <input id="f0" type="range" min="1" max="20" step="0.5" value="10"> Hz</label>
</div>
<div class="controls">
<button data-preset="0">u=1</button><button data-preset="1">u=2</button><button data-preset="2">u=4</button>
<button data-preset="4">u=16</button><button data-preset="8">u=256</button><button data-preset="-2">u=1/4</button>
<span class="small muted">β und 1−β hängen nur von u ab, nicht von f₀.</span>
</div>
<svg viewBox="0 0 560 230" role="img" aria-label="Beta-Punkt links der offenen oberen Grenze plus 1 mit Abstand balken">
<line x1="70" y1="120" x2="510" y2="120" stroke="#8ea4c7" stroke-width="2"/>
<line id="upper-distance-line" x1="422" y1="120" x2="510" y2="120" stroke="#7ee2a8" stroke-width="9" stroke-linecap="round"/>
<line x1="290" y1="106" x2="290" y2="134" stroke="#8ea4c7"/>
<text x="58" y="154" class="label">−1</text><text x="282" y="154" class="label">0</text><text x="500" y="154" class="label">+1</text>
<circle cx="70" cy="120" r="6" fill="#111827" stroke="#8ea4c7" stroke-width="2"/>
<circle id="upper-bound" cx="510" cy="120" r="10" fill="#111827" stroke="#ffcc66" stroke-width="3"/>
<circle id="beta-point" cx="422" cy="120" r="10" fill="#ff7b72"/>
<text id="point-label" x="434" y="92" class="label">β</text>
<text x="70" y="42" class="label">grüner Balken = 1−β &gt; 0; +1 ist offen</text>
</svg>
<pre id="calc" class="viz-output"></pre>
<p class="small">Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: betaRec entfalten</span></p>
</div></section>

<section id="proof-player" class="proof-player"><h2>3. Herleitung mit Proof Player (3 Schritte)</h2><div class="panel">
<p class="small muted"><strong>Ehrlichkeitsvermerk:</strong> Der Player folgt genau den drei
sichtbaren Beweiszeilen. Die algebraischen Äquivalenzen erklären ihre Wirkung; es werden
keine zusätzlichen Lean-Taktiken oder Hilfstheoreme erfunden.</p>
<div class="controls"><button id="prev">◀ Zurück</button><button id="next">Weiter ▶</button><button id="play">Automatisch ▶</button><button id="reset">↺ Neustart</button><button id="fullscreen">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="2" value="0" style="width:100%" aria-label="Beweisschritt">
<article class="step" data-formula="Schritt 1: unfold betaRec – Ziel wird (f₊−f₋)/(f₊+f₋) &lt; 1"><h3>1. Definition entfalten</h3>
<p class="formula">(f₊−f₋)/(f₊+f₋) &lt; 1</p>
<p><code>unfold betaRec</code> ersetzt ausschließlich die rekonstruierte Größe durch ihren
definierenden Quotienten. Die Strukturvoraussetzungen bleiben unverändert.</p>
<pre>theorem betaRec_lt_one : betaRec R &lt; 1 := by
  unfold betaRec</pre></article>
<article class="step" data-formula="Schritt 2: div_lt_one (fSum_pos R) – Nenner positiv, Ziel wird f₊−f₋ &lt; f₊+f₋"><h3>2. Mit positivem Nenner kürzen</h3>
<p class="formula">f₊−f₋ &lt; f₊+f₋</p>
<p><code>div_lt_one (fSum_pos R)</code> wendet die Äquivalenz für einen echt positiven
Nenner an. <code>fSum_pos R</code> liefert genau diese Nennerpositivität aus der Addition
der beiden positiven Frequenzen.</p>
<pre>exact (div_lt_one (fSum_pos R)).mpr (by ...)</pre></article>
<article class="step" data-formula="Schritt 3: linarith [R.hfMinus] – aus 0 &lt; f₋ folgt die strikte Zählerungleichung"><h3>3. Positivität von f₋ anwenden</h3>
<p class="formula">f₊−f₋ &lt; f₊+f₋ &nbsp; ⇔ &nbsp; 0 &lt; 2f₋</p>
<p><code>linarith [R.hfMinus]</code> schließt die lineare Ungleichung aus
<code>0 &lt; f₋</code>. Äquivalent bleibt der visualisierte Abstand
<code>1−β = 2f₋/(f₊+f₋)</code> echt positiv.</p>
<pre>exact (div_lt_one (fSum_pos R)).mpr (by linarith [R.hfMinus])</pre></article>
</div></section>

<section><h2>4. Berechenbare Beispiele (exakt)</h2><div class="panel">
<table><tr><th>u = f₊/f₋</th><th>f₀</th><th>f₊</th><th>f₋</th><th>β</th><th>1−β = 2/(u+1)</th></tr>
<tr><td>4</td><td>10</td><td>20</td><td>5</td><td>3/5</td><td>2/5</td></tr>
<tr><td>2</td><td>10</td><td>10√2</td><td>5√2</td><td>1/3</td><td>2/3</td></tr>
<tr><td>1</td><td>10</td><td>10</td><td>10</td><td>0</td><td>1</td></tr>
<tr><td>1/4</td><td>10</td><td>5</td><td>20</td><td>−3/5</td><td>8/5</td></tr>
<tr><td>16</td><td>10</td><td>40</td><td>5/2</td><td>15/17</td><td>2/17</td></tr>
<tr><td>256</td><td>10</td><td>160</td><td>5/8</td><td>255/257</td><td>2/257</td></tr></table>
<p class="small">Alle Zeilen erfüllen f₊·f₋=f₀² und β&lt;1. Die letzten beiden Zeilen zeigen
 den fallenden positiven Abstand; keine endliche Zeile erreicht +1. Die Presets rechnen
 β und 1−β zusätzlich aus den Frequenzen nach.</p></div></section>

<section><h2>5. Grenzfälle, Gegenbeispiele und Degeneration</h2><div class="grid">
<div class="panel"><h3>Grenzfälle im zulässigen Bereich</h3><ul>
<li><code>u=1</code>: f₊=f₋, β=0 und 1−β=1.</li>
<li><code>u→∞</code>: β→1 von unten und 1−β=2/(u+1)→0⁺. Für jedes endliche u&gt;0
bleiben β&lt;1 und 1−β&gt;0 strikt; +1 wird nicht erreicht.</li>
<li><code>u→0⁺</code>: β→−1 und 1−β→2. Das ist für die obere Schranke unkritisch;
die gesonderte untere Schranke wird hier nicht mitbewiesen.</li></ul></div>
<div class="panel"><h3>Gegenbeispiele bei verletzten Voraussetzungen</h3><ul>
<li>f₊=2, f₋=−1: Nenner 1, β=3, also β&lt;1 falsch. Es gibt keine
<code>RecipDoppler</code>-Instanz, weil <code>hfMinus</code> verletzt ist.</li>
<li>f₊=−2, f₋=1: Nenner −1, β=3, ebenfalls β&lt;1 falsch. Hier sind
<code>hfPlus</code> und die von <code>fSum_pos</code> benötigte Nennerpositivität verletzt.</li>
<li>f₊=1, f₋=−1: Nenner 0. Leans totalisierte Division liefert β=0 und damit degenerativ
eine wahre obere Schranke ohne zulässige Struktur. Das ist ein Semantik-Sonderfall,
<strong>kein</strong> Beweis allgemeiner Hypothesenunabhängigkeit.</li></ul></div></div></section>

<section><h2>6. Tatsächliche formale Abhängigkeiten, Axiome und Prüfbelege</h2><div class="panel">
<p><strong>Direkte Importabhängigkeit:</strong> <a href="https://github.com/error-wtf/beweise/blob/{COMMIT}/{DEP_REL}">DiscreteSagnacTicks.lean</a>
(SHA-256 <code>{DEP_SHA}</code>), die ihrerseits nur Mathlib importiert. Der Kernel-Record listet
<strong>typeDeps</strong> ({len(rec["typeDeps"])} Einträge) und <strong>proofDeps</strong>
({len(rec["proofDeps"])} Einträge) getrennt; syntaktische Domain-<code>deps</code> des Atlas
werden nicht als formale Beweisabhängigkeiten ausgegeben.</p>
<details><summary>typeDeps ({len(rec["typeDeps"])} Einträge, vollständig)</summary><ul>{type_deps}</ul></details>
<details><summary>proofDeps ({len(rec["proofDeps"])} Einträge, vollständig)</summary><ul>{proof_deps}</ul></details>
<p><strong>Axiome des Ziels:</strong> genau <code>Classical.choice</code>, <code>Quot.sound</code>,
<code>propext</code> — deckungsgleich mit der Whitelist. Die Ziel-voran-Axiomprobe deckt alle 41
Theoreme/Lemmata des Moduls ab (41/41, kein <code>sorryAx</code>). <strong>Prüfbelege:</strong>
<a href="../{EV}/run1/compile.log">Compile</a> · <a href="../{EV}/run1/kernel-export.raw.log">Kernel-Export roh</a> ·
<a href="../{EV}/run1/axiom-probe.log">Axiomprobe</a> · <a href="../{EV}/run1/target.jsonl">Zielrecord</a> ·
<a href="../{EV}/receipt.json">Receipt</a> · <a href="../{EV}/reproduction-inputs.json">Fixed Inputs</a>.
Zwei unabhängige Reproduktionsläufe erzeugten byte-identische Artefakte und identische
Olean-Hashes; der Zielrecord ist deep-JSON-gleich mit dem Pin. <strong>Nicht behauptet:</strong>
ein unabhängiger Nanoda-Replay, eine externe Drittprüfung oder ein Gesamt-Repository-Build.</p></div></section>

<section><h2>7. Vollständiger Original-Lean-Code (byte-exakt)</h2><div class="panel">
<p class="small">Gesamte Datei <code>DynamicReciprocalFrequencyReconstruction.lean</code>, {len(source.encode("utf-8"))} Bytes,
SHA-256 <code>{SOURCE_SHA}</code>, Stand Commit <code>0bf3722</code>. Das Zieltheorem steht in Zeilen 64–66;
<code>fSum_pos</code> in Zeile 58 und die Definition <code>betaRec</code> in Zeile 47.</p>
<details><summary>Gesamte Quelle anzeigen</summary><pre>{source_html}</pre></details></div></section>

<section><h2>8. Wissenschaftliche Bedeutung, Gültigkeitsgrenzen und Historie</h2><div class="panel">
<p>Die obere Schranke β&lt;1 ist eine eigenständige Komponente des zulässigen
Parameterbereichs. Sie allein beweist weder −1&lt;β noch die Intervallmitgliedschaft;
die Kombination beider Schranken ist auf der Schwester-Seite
<a href="ssz-v26-freq-betarec-mem-ioo.html">−1&lt;β&lt;1</a> gesondert kuratiert.
Zusammen mit <a href="ssz-v26-freq-betarec-sq-add-drec-sq.html">β²+D²=1</a> wird der
algebraische Parameterzusammenhang sichtbar; daraus folgt keine physikalische Uhrenselektion.</p>
<p><strong>Gültigkeitsgrenzen:</strong> Die Doppler-Produktidentität und f₀ sind Bestandteil
der Struktur, aber keine direkten proofDeps dieses Zielrecords. Aus dem Theorem folgen keine
Messanordnung und keine empirische Bestätigung. Die Gegenbeispiele zeigen konkret das
Versagen bei verletzter Positivität; der totalisierte Divisionsfall beweist keine allgemeine
Unabhängigkeit von Voraussetzungen.</p>
<p><strong>Quellenrevision und Historie:</strong> Das Theorem ist in den Fassungen
<code>e033990af3ba34e1dca1d2f21a4570ee6141f190</code>,
<code>2dc7467bae070633b8525f39697ec8c4ab312c8d</code> und am aktuellen HEAD
<code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code> in Zeilen 64–66
<strong>byte-identisch</strong> (126 Bytes, Block-SHA-256
<code>83c843e6481ccdc1765a82296924ad0279cbc4e15debb56e3beb4bcfeff62ca1</code>), direkt per
<code>git show</code> verglichen: <a href="../{EV}/history-verification.json">history-verification.json</a>.
Eine allgemeine Versionsunabhängigkeit über diese drei Fassungen hinaus wird nicht behauptet;
dieser Datensatz ist die erste individuelle Kuration dieser Deklaration.</p></div></section>

<section><h2>9. English version</h2><div class="panel">
<h3>Statement and hypotheses</h3>
<p>For every <code>RecipDoppler</code> structure <code>R</code>, the reconstructed parameter
<code>β=(fPlus−fMinus)/(fPlus+fMinus)</code> satisfies <strong>β&lt;1</strong>. The proof uses
positive <code>fPlus</code> and <code>fMinus</code> through <code>fSum_pos</code>, and directly
uses <code>0&lt;fMinus</code>. The product identity and <code>f0</code> are not direct proof
dependencies of this target record.</p>
<h3>Derivation</h3>
<ol><li><code>unfold betaRec</code> exposes the quotient.</li>
<li><code>div_lt_one (fSum_pos R)</code> reduces the goal to
<code>fPlus−fMinus &lt; fPlus+fMinus</code>.</li>
<li><code>linarith [R.hfMinus]</code> closes this strict linear inequality from
<code>0&lt;fMinus</code>.</li></ol>
<p>Equivalently, <code>1−β=2·fMinus/(fPlus+fMinus)=2/(u+1)&gt;0</code> for
<code>u=fPlus/fMinus&gt;0</code>.</p>
<h3>Examples, counterexamples and limits</h3>
<p>u=4 gives β=3/5 and 1−β=2/5; u=1 gives β=0 and distance 1; u=256 gives
β=255/257 and distance 2/257. As u→∞, β approaches +1 from below without reaching it.
If fPlus=2 and fMinus=−1, or fPlus=−2 and fMinus=1, then β=3 and the upper bound fails
outside the hypotheses. Lean's totalized division at zero denominator is only a degenerate
semantic case, not general hypothesis independence.</p>
<h3>Formal scope</h3>
<p>The target record has 8 typeDeps and 157 proofDeps and exactly the standard axioms
<code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>. Evidence comprises
a fresh warning-as-error compile, trustLevel-0 export, a target-first 41/41 axiom probe without
<code>sorryAx</code>, and two byte-identical reproduction runs with pin equality. No physical
clock selection, measurement validation, independent Nanoda replay, external third-party review,
or whole-repository build is claimed.</p></div></section>
</main><script>
(function(){{
var logu=document.getElementById('logu'),f0el=document.getElementById('f0');
var presets={{'0':0,'1':1,'2':2,'4':4,'8':8,'-2':-2}};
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
  var betaFreq=(fPlus-fMinus)/(fPlus+fMinus);
  var betaU=(u-1)/(u+1),delta=betaFreq-betaU;
  var distanceFreq=2*fMinus/(fPlus+fMinus),distanceU=2/(u+1);
  var x=X(betaFreq),p=document.getElementById('beta-point');
  p.setAttribute('cx',x);
  document.getElementById('point-label').setAttribute('x',Number(x)+12);
  document.getElementById('upper-distance-line').setAttribute('x1',x);
  var lines=['u=f₊/f₋='+u.toFixed(6)+',  f₀='+f0.toFixed(2)+' Hz',
    'f₊='+fPlus.toFixed(9)+',  f₋='+fMinus.toFixed(9),
    'β(Frequenzen)=(f₊−f₋)/(f₊+f₋)='+betaFreq.toFixed(9),
    'β(u)=(u−1)/(u+1)='+betaU.toFixed(9)+',  Differenz='+delta.toExponential(3),
    '1−β(Frequenzen)=2f₋/(f₊+f₋)='+distanceFreq.toFixed(9)+' > 0: '+(distanceFreq>0),
    '1−β(u)=2/(u+1)='+distanceU.toFixed(9)+' > 0: '+(distanceU>0),
    'obere Schranke β<1: '+(betaFreq<1)+',  Endpunkt +1 erreicht: '+(betaFreq===1)];
  var exact=exactBeta(Number(logu.value));
  if(exact){{
    var bn=exact.n,bd=exact.d;
    lines.push('exakt: β='+frac(bn,bd)+', 1−β='+frac(bd-bn,bd));
  }}
  document.getElementById('calc').textContent=lines.join(String.fromCharCode(10));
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
