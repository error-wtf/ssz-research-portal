#!/usr/bin/env python3
"""Build the individual positivity proof page for drec_pos-fca6caf990.

The page follows the actual rw/div_pos proof. Byte-exact source, kernel
 dependencies, receipt, history, exact examples and counterexamples are pinned.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import html
import json
import math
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
PIN = ROOT / "data/proof-atlas/kernel-exports/ssz_v26_freq_drec_pos.jsonl"
OUT = ROOT / "proofs/ssz-v26-freq-drec-pos.html"
EV = "data/proof-atlas/evidence/v26_freq_drec_pos_b64ceaa0_0bf3722"
RECEIPT_SHA = "8ede839f9afe6e0aef64b539bcebc79fb1d04b3b9c14776deb2806f00bde608a"
HISTORY_SHA = "13b7600a28d6c17db54feb45e4fa0bf14bbb216c055bd248b8f090f3a6bddca9"
BLOCK_SHA = "2a0e00055afb938be5d04f54f7329b16c42fb485d3bd7436005aa751224869fc"
TARGET_BLOCK = [
    "theorem dRec_pos : 0 < dRec R := by",
    "  rw [dRec_eq_div R]",
    "  exact div_pos (by linarith [R.hf0]) (fSum_pos R)",
]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sqrt_fraction(value: Fraction) -> Fraction:
    n = math.isqrt(value.numerator)
    d = math.isqrt(value.denominator)
    assert n * n == value.numerator and d * d == value.denominator
    return Fraction(n, d)


def main() -> int:
    source_path = REPO / SOURCE_REL
    dep_path = REPO / DEP_REL
    assert sha(source_path) == SOURCE_SHA, "target source hash mismatch"
    assert sha(dep_path) == DEP_SHA, "dependency source hash mismatch"
    source = source_path.read_text(encoding="utf-8")
    assert source.splitlines()[92:95] == TARGET_BLOCK, "target lines 93-95 mismatch"
    records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines()
               if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == "SSZ.V26.Freq.dRec_pos"
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert len(rec["typeDeps"]) == 8 and len(rec["proofDeps"]) == 153
    required = {
        "SSZ.V26.Freq.dRec_eq_div", "div_pos", "SSZ.V26.Freq.fSum_pos",
        "SSZ.V26.Freq.RecipDoppler.hf0",
    }
    assert required <= set(rec["proofDeps"]), "required proofDeps missing"
    not_direct = {
        "SSZ.V26.Freq.gammaRec_pos", "SSZ.V26.Freq.dRec_eq_inv_gammaRec",
        "SSZ.V26.Freq.RecipDoppler.hfPlus", "SSZ.V26.Freq.RecipDoppler.hfMinus",
        "SSZ.V26.Freq.RecipDoppler.hprod", "SSZ.V26.Freq.sqrt_fPlus_fMinus",
        "SSZ.V26.Freq.one_le_gammaRec",
    }
    assert not not_direct & set(rec["proofDeps"]), "unexpected direct target proofDep"
    receipt_path = ROOT / EV / "receipt.json"
    history_path = ROOT / EV / "history-verification.json"
    assert sha(receipt_path) == RECEIPT_SHA
    assert sha(history_path) == HISTORY_SHA
    history = json.loads(history_path.read_text(encoding="utf-8"))
    assert history["allByteIdentical"] is True
    assert history["results"][0]["blockSha256"] == BLOCK_SHA
    assert history["results"][0]["blockBytes"] == 108

    # Independent exact-arithmetic checks for all rational table rows.
    expected = {
        Fraction(1): (Fraction(10), Fraction(10), Fraction(20), Fraction(1)),
        Fraction(4): (Fraction(20), Fraction(5), Fraction(25), Fraction(4, 5)),
        Fraction(1, 4): (Fraction(5), Fraction(20), Fraction(25), Fraction(4, 5)),
        Fraction(16): (Fraction(40), Fraction(5, 2), Fraction(85, 2), Fraction(8, 17)),
        Fraction(1, 16): (Fraction(5, 2), Fraction(40), Fraction(85, 2), Fraction(8, 17)),
        Fraction(256): (Fraction(160), Fraction(5, 8), Fraction(1285, 8), Fraction(32, 257)),
        Fraction(1, 256): (Fraction(5, 8), Fraction(160), Fraction(1285, 8), Fraction(32, 257)),
    }
    for u, (fp, fm, total, drec) in expected.items():
        root_u = sqrt_fraction(u)
        assert fp * fm == 100 and fp / fm == u
        assert fp + fm == total
        assert drec == 20 / total == 2 * root_u / (u + 1)
        assert total > 0 and drec > 0
        gamma = total / 20
        assert drec * gamma == 1  # optional sister check, not a proof premise
    assert math.isclose(20 / (15 * math.sqrt(2)), 2 * math.sqrt(2) / 3,
                        rel_tol=0.0, abs_tol=1e-15)
    # Counterexamples and the distinct negative-f0 rewrite failure.
    assert 4 / (-2 + -2) == -1 < 0
    assert not (0 < 0)  # totalized zero numerator/denominator examples give dRec=0
    original_negative_f0 = 2 * math.sqrt(4) / (2 + 2)
    simplified_negative_f0 = 2 * -2 / (2 + 2)
    assert original_negative_f0 == 1 and simplified_negative_f0 == -1
    assert original_negative_f0 != simplified_negative_f0

    type_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["proofDeps"])
    replacements = {
        "@@SOURCE_SHA@@": SOURCE_SHA,
        "@@DEP_SHA@@": DEP_SHA,
        "@@COMMIT@@": COMMIT,
        "@@SOURCE_REL@@": SOURCE_REL,
        "@@DEP_REL@@": DEP_REL,
        "@@EV@@": EV,
        "@@ELABORATED@@": html.escape(rec["elaboratedType"]),
        "@@TYPE_DEPS@@": type_deps,
        "@@PROOF_DEPS@@": proof_deps,
        "@@TYPE_COUNT@@": str(len(rec["typeDeps"])),
        "@@PROOF_COUNT@@": str(len(rec["proofDeps"])),
        "@@SOURCE_BYTES@@": str(len(source.encode("utf-8"))),
        "@@SOURCE_HTML@@": html.escape(source),
        "@@BLOCK_SHA@@": BLOCK_SHA,
        "@@RECEIPT_SHA@@": RECEIPT_SHA,
        "@@HISTORY_SHA@@": HISTORY_SHA,
    }
    page = r"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico"><title>dRec_pos – interaktiver Positivitätsbeweis für D &gt; 0</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html">Proof Atlas</a> · <a href="../index.html">Portal-Übersicht</a> · <a href="ssz-v26-freq-gammarec-pos.html">gesondert: γ&gt;0</a> · <a href="ssz-v26-freq-drec-eq-inv-gammarec.html">D=1/γ</a></nav>
<header id="theorem-detail"><span class="badge">KERNEL_AUDITED · UNBEDINGT IM FORMALEN KONTEXT</span>
<h1><code>SSZ.V26.Freq.dRec_pos</code></h1>
<p class="muted">Eigene Beweisseite · beweise@<code>0bf3722</code> · DynamicReciprocalFrequencyReconstruction.lean:93–95<br>
Quell-SHA-256: <code>@@SOURCE_SHA@@</code></p>
<p><a href="https://github.com/error-wtf/beweise/blob/@@COMMIT@@/@@SOURCE_REL@@#L93-L95">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_drec_pos.jsonl">Kernel-Export (Pin)</a> · <a href="../@@EV@@/receipt.json">Prüf-Receipt</a> · <a href="../@@EV@@/run1/reproduction.json">Lauf 1</a> · <a href="../@@EV@@/run2/reproduction.json">Lauf 2</a> · <a href="../@@EV@@/history-verification.json">Historienvergleich</a></p></header>

<section class="panel"><h2>1. Exakte Aussage, Voraussetzungen und Definitionen</h2>
<pre>theorem dRec_pos : 0 &lt; dRec R := by
  rw [dRec_eq_div R]
  exact div_pos (by linarith [R.hf0]) (fSum_pos R)</pre>
<p class="formula">Behauptung: 0 &lt; D &nbsp; mit &nbsp; D = 2√(f₊·f₋)/(f₊+f₋).</p>
<p><code>RecipDoppler</code> (Zeilen 35–42) liefert <code>0&lt;fPlus</code>, <code>0&lt;fMinus</code>,
<code>0&lt;f0</code> und <code>fPlus*fMinus=f0^2</code>. <code>dRec</code> steht in Zeile 53,
<code>fSum_pos</code> in Zeile 58 und die vereinfachte Formel <code>dRec_eq_div</code>
in Zeilen 85–87: D=2f₀/(f₊+f₋). Der gezeigte Beweis benutzt allein die Positivität
von Zähler und Nenner dieses Quotienten; weder γ&gt;0 noch D=1/γ werden vorausgesetzt.</p>
<p><strong>Abhängigkeits-Abgrenzung (Pin-geprüft):</strong> Die 153 proofDeps enthalten direkt
<code>dRec_eq_div</code>, <code>div_pos</code>, <code>fSum_pos</code> und
<code>RecipDoppler.hf0</code>. <code>gammaRec_pos</code>, <code>dRec_eq_inv_gammaRec</code>,
<code>hfPlus</code>, <code>hfMinus</code>, <code>hprod</code>,
<code>sqrt_fPlus_fMinus</code> und <code>one_le_gammaRec</code>
sind keine direkten proofDeps. hfPlus/hfMinus wirken transitiv über <code>fSum_pos</code>;
hf0, hprod und die Wurzelidentität wirken transitiv über <code>dRec_eq_div</code>.</p>
<h3>Elaborierter Typ (trustLevel 0)</h3><pre>@@ELABORATED@@</pre>
<table><tr><th>Prüfung</th><th>Evidenz</th></tr>
<tr><td>Frischer Compile</td><td>Zielmodul + direkte Importabhängigkeit, <code>-DwarningAsError=true</code>, Exit 0, <a href="../@@EV@@/run1/compile.log">compile.log</a> mit <code>ENDE 0</code></td></tr>
<tr><td>Kernel/Typ</td><td>8 typeDeps/153 proofDeps und Axiome im <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_drec_pos.jsonl">Pin</a>, trustLevel 0</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; Ziel-voran-Probe 41/41 ohne <code>sorryAx</code></td></tr>
<tr><td>Reproduktion</td><td>Zwei Invocationen von <a href="../scripts/reproduce_v26_freq_drec_pos_unit.py">reproduce_v26_freq_drec_pos_unit.py</a>: sechs Artefakte byte-identisch, Olean-Hashes laut Reports identisch, Record deep-JSON-gleich</td></tr>
<tr><td>Review</td><td>Status in der Kuration; <a href="../data/proof-atlas/review/v26-freq-drec-pos.md">Schema-2-Review</a> und <a href="../data/proof-atlas/review/v26-freq-drec-pos-principles.csv">achtzeiliges Goldset</a></td></tr></table></section>

<section id="visualization"><h2>2. Interaktive Veranschaulichung: positive Zähler- und Nennergröße</h2><div class="panel">
<p>Setze <span class="formula">N=2f₀</span> und <span class="formula">S=f₊+f₋</span>.
Der Beweis zeigt <span class="formula">N&gt;0</span> und <span class="formula">S&gt;0</span>,
woraus <code>div_pos</code> unmittelbar <span class="formula">D=N/S&gt;0</span> liefert.
Mit <span class="formula">u=f₊/f₋&gt;0</span>, f₊=f₀√u und f₋=f₀/√u gilt zusätzlich
<span class="formula">D=2√u/(u+1)</span>. Balken und D-Punkt werden live aus den
Frequenzen berechnet; die u-Formel ist ein unabhängiger zweiter Rechenweg, nicht die
Voraussetzung des Beweises.</p>
<div class="controls"><label>log₂(u) <input id="logu" type="range" min="-8" max="8" step="0.05" value="2"></label>
<label>f₀ <input id="f0" type="range" min="1" max="20" step="0.5" value="10"> Hz</label></div>
<div class="controls"><button data-preset="0">u=1</button><button data-preset="1">u=2</button><button data-preset="2">u=4</button>
<button data-preset="-2">u=1/4</button><button data-preset="4">u=16</button><button data-preset="-4">u=1/16</button>
<button data-preset="8">u=256</button><button data-preset="-8">u=1/256</button></div>
<svg viewBox="0 0 560 330" role="img" aria-label="Positive doppelte Referenzfrequenz und positive Frequenzsumme ergeben positiven D-Wert">
<rect class="plot-background" x="0" y="0" width="560" height="330"/>
<text x="70" y="35" class="label">N = 2·f₀ &gt; 0</text><line x1="70" y1="48" x2="510" y2="48" stroke="#8ea4c7"/>
<rect id="numerator-bar" x="70" y="54" width="180" height="24" fill="#7ee2a8"/><text id="numerator-label" x="70" y="98" class="label"></text>
<text x="70" y="130" class="label">S = f₊+f₋ &gt; 0</text><line x1="70" y1="143" x2="510" y2="143" stroke="#8ea4c7"/>
<rect id="denominator-bar" x="70" y="149" width="360" height="24" fill="#78dce8"/><text id="denominator-label" x="70" y="193" class="label"></text>
<text x="70" y="225" class="label">D = N/S auf der positiven Halbachse; 0 ist offen</text>
<line x1="70" y1="270" x2="510" y2="270" stroke="#8ea4c7" stroke-width="2"/>
<line id="positive-distance-line" x1="70" y1="270" x2="270" y2="270" stroke="#7ee2a8" stroke-width="9" stroke-linecap="round"/>
<circle id="zero-bound" cx="70" cy="270" r="10" fill="#111827" stroke="#ffcc66" stroke-width="3"/>
<circle id="drec-point" cx="270" cy="270" r="10" fill="#ff7b72"/><text id="drec-label" x="282" y="248" class="label">D</text>
<text x="58" y="304" class="label">0</text><text x="470" y="304" class="label">D&gt;0</text></svg>
<pre id="calc" class="viz-output"></pre>
<pre id="sister-calc" class="viz-output" hidden></pre>
<div class="controls"><label><input id="sister-check" type="checkbox"> Optional: Schwester-Check D·γ=1 anzeigen</label></div>
<p class="small"><strong>Keine Beweisprämisse:</strong> Der optionale Check berechnet γ
unabhängig aus der u-Formel und vergleicht D·γ mit 1. Er führt keine Lean-Schwester-Theoreme
aus und ist standardmäßig aus; der obige Positivitätsbeweis und der Proof Player verwenden ihn nicht.</p>
<p class="small">Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: dRec_eq_div anwenden</span></p>
</div></section>

<section id="proof-player" class="proof-player"><h2>3. Vollständige Herleitung mit Proof Player (3 Schritte)</h2><div class="panel">
<p class="small muted"><strong>Ehrlichkeitsvermerk:</strong> Lean hat hier nur zwei Taktikzeilen.
Schritt 2 zerlegt lediglich die beiden Argumente des einen <code>exact div_pos …</code>-Terms;
es erfindet keine zusätzliche Taktik und kein Hilfstheorem.</p>
<div class="controls"><button id="prev">◀ Zurück</button><button id="next">Weiter ▶</button><button id="play">Automatisch ▶</button><button id="reset">↺ Neustart</button><button id="fullscreen">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="2" value="0" style="width:100%" aria-label="Beweisschritt">
<article class="step" data-formula="Schritt 1: rw [dRec_eq_div R] – Ziel wird 0 &lt; 2f₀/(f₊+f₋)"><h3>1. Auf die dividierte Form wechseln</h3>
<p class="formula">0 &lt; 2f₀/(f₊+f₋)</p><p><code>rw [dRec_eq_div R]</code> ersetzt D durch
den Quotienten. Dieses Schwester-Theorem entfaltet <code>dRec</code> und benutzt
<code>sqrt_fPlus_fMinus</code>; dadurch gehen f₀ und die Produktidentität transitiv ein.</p>
<pre>rw [dRec_eq_div R]</pre></article>
<article class="step" data-formula="Schritt 2: Argumente von div_pos – 0 &lt; 2f₀ und 0 &lt; f₊+f₋"><h3>2. Beide Positivitätsargumente bereitstellen</h3>
<p class="formula">by linarith [R.hf0]: 0 &lt; 2f₀ &nbsp;·&nbsp; fSum_pos R: 0 &lt; f₊+f₋</p>
<p><code>linarith [R.hf0]</code> liefert die Zählerpositivität. <code>fSum_pos</code> ist
<code>add_pos R.hfPlus R.hfMinus</code>; die Positivität des Nenners kommt also transitiv
aus beiden Frequenzhypothesen. Dies sind genau die beiden Argumente des folgenden Terms,
in der gleichen Reihenfolge wie im Original.</p>
<pre>by linarith [R.hf0]
fSum_pos R</pre></article>
<article class="step" data-formula="Schritt 3: exact div_pos … – Quotient positiv geschlossen"><h3>3. div_pos schließt den Quotienten</h3>
<p class="formula">0 &lt; N &nbsp; und &nbsp; 0 &lt; S &nbsp; ⇒ &nbsp; 0 &lt; N/S</p>
<p>Genau darauf wendet <code>div_pos</code> die gezeigten Argumente an. Es werden weder
<code>gammaRec_pos</code> noch <code>dRec_eq_inv_gammaRec</code>, <code>one_le_gammaRec</code>
oder eine physikalische Eigenzeit-Interpretation benötigt.</p>
<pre>exact div_pos (by linarith [R.hf0]) (fSum_pos R)</pre></article>
</div></section>

<section><h2>4. Berechenbare Beispiele (exakt)</h2><div class="panel">
<table><tr><th>u=f₊/f₋</th><th>f₀</th><th>f₊</th><th>f₋</th><th>N=2f₀</th><th>S=f₊+f₋</th><th>D=N/S</th></tr>
<tr><td>1</td><td>10</td><td>10</td><td>10</td><td>20</td><td>20</td><td><strong>1</strong></td></tr>
<tr><td>2</td><td>10</td><td>10√2</td><td>5√2</td><td>20</td><td>15√2</td><td><strong>2√2/3</strong></td></tr>
<tr><td>4</td><td>10</td><td>20</td><td>5</td><td>20</td><td>25</td><td><strong>4/5</strong></td></tr>
<tr><td>1/4</td><td>10</td><td>5</td><td>20</td><td>20</td><td>25</td><td><strong>4/5</strong></td></tr>
<tr><td>16</td><td>10</td><td>40</td><td>5/2</td><td>20</td><td>85/2</td><td><strong>8/17</strong></td></tr>
<tr><td>1/16</td><td>10</td><td>5/2</td><td>40</td><td>20</td><td>85/2</td><td><strong>8/17</strong></td></tr>
<tr><td>256</td><td>10</td><td>160</td><td>5/8</td><td>20</td><td>1285/8</td><td><strong>32/257</strong></td></tr>
<tr><td>1/256</td><td>10</td><td>5/8</td><td>160</td><td>20</td><td>1285/8</td><td><strong>32/257</strong></td></tr></table>
<p class="small">Alle Zeilen erfüllen f₊·f₋=f₀²=100, N&gt;0, S&gt;0 und D&gt;0.
Die Symmetrie D(u)=D(1/u) vertauscht nur die Frequenzen. Die interaktiven Presets
reproduzieren die rationalen Zeilen exakt; u=2 bleibt bewusst eine irrationale Dezimalanzeige.</p></div></section>

<section><h2>5. Grenzfälle, Gegenbeispiele und Degeneration</h2><div class="grid">
<div class="panel"><h3>Grenzfälle im zulässigen Bereich</h3><ul>
<li><code>u=1</code>: f₊=f₋=f₀, N=S=2f₀ und D=1&gt;0.</li>
<li><code>u→0⁺</code> oder <code>u→∞</code>: D=2√u/(u+1)→0; der Wert bleibt für
jedes endliche positive u strikt positiv und erreicht 0 nicht.</li>
<li>Die offene untere Grenze 0 ist kein zulässiger endlicher Frequenzwert.
Die gesonderte Reziprozität D=1/γ steht auf der <a href="ssz-v26-freq-drec-eq-inv-gammarec.html">Schwester-Seite</a>
und ist kein Baustein dieses Beweises.</li></ul></div>
<div class="panel"><h3>Gegenbeispiele und eine wichtige Unterscheidung</h3><ul>
<li>f₊=f₋=−2, f₀=2: hprod und hf0 können weiterhin gelten, aber hfPlus/hfMinus
sind verletzt. N=4, S=−4 und D=−1&lt;0; die Positivität des Nenners ist tragend.</li>
<li>f₊=2, f₋=−1: <code>hfMinus</code> und <code>hprod</code> sind verletzt.
<code>Real.sqrt(−2)=0</code>, also Zähler 0 und Leans Division ergibt D=0/1=0.</li>
<li>f₊=1, f₋=−1: <code>hfMinus</code> und <code>hprod</code> sind verletzt; Zähler und
Nenner sind 0, auch 0/0=0 liefert kein positives D.</li>
<li><strong>Negatives f₀ ist anders zu behandeln:</strong> bei f₊=f₋=2 und f₀=−2 ist die
ursprüngliche Definition weiterhin D=2√4/4=1&gt;0, aber die vereinfachte Formel ergäbe
2·−2/4=−1. Dann ist <code>dRec_eq_div</code> außerhalb hf0 falsch und der gezeigte
Beweisweg unzulässig. Das ist <strong>kein</strong> Gegenbeispiel zur ursprünglichen
Positivität bei positiven f₊,f₋, sondern ein Gegenbeispiel zur Rewrite-Formel.</li></ul></div></div>
<p class="small"><strong>Formale Negativkontrollen:</strong> Die genannten Lean-Semantiken und
Rechenfälle sind in 16 benannten <code>Theorem</code>-Deklarationen tatsächlich frisch kompiliert:
<a href="../@@EV@@/negative-controls/NegativeControls.lean">NegativeControls.lean</a>,
<a href="../@@EV@@/negative-controls/run1/compile.log">Compile- und Axiomlog</a> und
<a href="../@@EV@@/negative-controls/run1/reproduction.json">Report</a>. Zwei Läufe sind
byte-identisch, 16/16 Axiomzeilen ohne <code>sorryAx</code>, Exit 0/0/0. Die verworfenen
ersten Versuche mit falschem Dependency-Pin beziehungsweise unnormalisierten mehrzeiligen
Axiomzeilen bleiben unter <a href="../@@EV@@/negative-controls/failed-run1-dependency-pin/compile.log">failed-run1-dependency-pin</a>
und <a href="../@@EV@@/negative-controls/failed-run2-axiom-line-wrap/compile.log">failed-run2-axiom-line-wrap</a>
sichtbar; nur Pin beziehungsweise Runner-Parsing wurden in begründeten Control-Revisionen
korrigiert, Zielquelle und die 16 Kontrollen blieben unverändert.</p></section>

<section><h2>6. Tatsächliche formale Abhängigkeiten, Axiome und Prüfbelege</h2><div class="panel">
<p><strong>Direkte Importabhängigkeit:</strong> <a href="https://github.com/error-wtf/beweise/blob/@@COMMIT@@/@@DEP_REL@@">DiscreteSagnacTicks.lean</a>
(SHA-256 <code>@@DEP_SHA@@</code>), die nur Mathlib importiert. Der Kernel-Record trennt
<strong>typeDeps</strong> (@@TYPE_COUNT@@ Einträge) und <strong>proofDeps</strong>
(@@PROOF_COUNT@@ Einträge); syntaktische Atlas-<code>deps</code> werden nicht als formale
Beweisabhängigkeiten ausgegeben.</p>
<details><summary>typeDeps (@@TYPE_COUNT@@ Einträge, vollständig)</summary><ul>@@TYPE_DEPS@@</ul></details>
<details><summary>proofDeps (@@PROOF_COUNT@@ Einträge, vollständig)</summary><ul>@@PROOF_DEPS@@</ul></details>
<p><strong>Axiome:</strong> genau <code>Classical.choice</code>, <code>Quot.sound</code>,
<code>propext</code>. Ziel-voran-Probe 41/41 ohne <code>sorryAx</code>. <strong>Belege:</strong>
<a href="../@@EV@@/run1/compile.log">Compile</a> · <a href="../@@EV@@/run1/kernel-export.raw.log">Export roh</a> ·
<a href="../@@EV@@/run1/axiom-probe.log">Axiomprobe</a> · <a href="../@@EV@@/run1/target.jsonl">Zielrecord</a> ·
<a href="../@@EV@@/receipt.json">Receipt</a> · <a href="../@@EV@@/reproduction-inputs.json">Fixed Inputs</a>.
Zwei Läufe erzeugten byte-identische Artefakte und laut Reports identische Olean-Hashes.
<strong>Nicht behauptet:</strong> Nanoda-Replay, externe Drittprüfung oder Gesamt-Repository-Build.</p></div></section>

<section><h2>7. Vollständiger Original-Lean-Code (byte-exakt)</h2><div class="panel">
<p class="small">Gesamte Datei <code>DynamicReciprocalFrequencyReconstruction.lean</code>,
@@SOURCE_BYTES@@ Bytes, SHA-256 <code>@@SOURCE_SHA@@</code>, Commit <code>0bf3722</code>.
Das Zieltheorem steht in Zeilen 93–95; <code>dRec</code> in Zeile 53,
<code>fSum_pos</code> in Zeile 58 und <code>dRec_eq_div</code> in Zeilen 85–87.</p>
<details><summary>Gesamte Quelle anzeigen</summary><pre>@@SOURCE_HTML@@</pre></details></div></section>

<section><h2>8. Wissenschaftliche Bedeutung, Gültigkeitsgrenzen und Historie</h2><div class="panel">
<p>Die Positivität 0&lt;D ist die minimale ordnungstheoretische Bedingung für den
reziproken rekonstruierten Lorentzfaktor und eine eigenständige Komponente der späteren
Eigenzeit- und Reziprozitätsbetrachtungen. Sie wird hier nicht aus der stärkeren
Schwester-Aussage D=1/γ abgeleitet.</p>
<p><strong>Gültigkeitsgrenzen:</strong> Die reziproke Doppler-Beziehung bleibt eine
Strukturhypothese und geht über <code>dRec_eq_div</code> transitiv ein. Aus 0&lt;D
folgen keine physikalische Uhrenselektion, Messanordnung oder empirische Bestätigung.
Die Gegenbeispiele außerhalb der Struktur und der negative-f₀-Fall verhindern eine
unzulässige Verallgemeinerung des Rewrite-Wegs.</p>
<p><strong>Historie:</strong> Zeilen 93–95 sind in <code>e033990af3ba34e1dca1d2f21a4570ee6141f190</code>,
<code>2dc7467bae070633b8525f39697ec8c4ab312c8d</code> und HEAD
<code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code> byte-identisch (108 Bytes,
Block-SHA-256 <code>@@BLOCK_SHA@@</code>), direkt per <code>git show</code> verglichen:
<a href="../@@EV@@/history-verification.json">history-verification.json</a>.
Die ungekürzten Text-Snapshots und ihre Hashes liegen unter
<a href="../@@EV@@/history/README.md">history/</a>; ihre Git-Herkunft bleibt Coordinator-Evidenz,
Inhalt und Block-Hashes sind an den Textdateien unabhängig nachrechenbar.
Receipt-SHA-256 <code>@@RECEIPT_SHA@@</code>, Historien-SHA-256 <code>@@HISTORY_SHA@@</code>.
Keine allgemeine Versionsunabhängigkeit darüber hinaus; dies ist die erste individuelle
Kuration dieser Deklaration.</p></div></section>

<section><h2>9. English version</h2><div class="panel">
<h3>Statement and derivation</h3><p>For every <code>RecipDoppler</code> structure,
<code>D=2√(fPlus·fMinus)/(fPlus+fMinus)</code> satisfies <strong>0&lt;D</strong>.
The proof first rewrites with <code>dRec_eq_div</code> to
<code>D=2f0/(fPlus+fMinus)</code>. Then <code>div_pos</code> receives
<code>by linarith [R.hf0]</code>, hence <code>0&lt;2f0</code>, and
<code>fSum_pos R</code>, hence <code>0&lt;fPlus+fMinus</code>. Neither
<code>gammaRec_pos</code> nor <code>dRec_eq_inv_gammaRec</code> is used.</p>
<h3>Interactive meaning and exact examples</h3><p>With u=fPlus/fMinus&gt;0,
<code>D=2√u/(u+1)</code>. The visualization independently computes the positive numerator
N=2f0, positive denominator S=fPlus+fMinus and quotient N/S. At f0=10, u=4 gives
fPlus=20, fMinus=5, N=20, S=25 and D=4/5; u=1/4 gives the same D. u=16 gives D=8/17,
and u=256 or 1/256 gives D=32/257. All are strictly positive. An optional, default-off
sister check displays D·γ=1 but is not a premise of the proof player.</p>
<h3>Counterexamples and scope</h3><p>fPlus=fMinus=−2 and f0=2 can preserve the product
identity and f0&gt;0 but give a negative denominator and D=−1. Zero-numerator and
zero-denominator totalization can yield D=0, so strict positivity fails outside the
hypotheses. A negative f0 requires a separate distinction: the original square-root
definition may remain positive, while the simplified division formula and therefore
this rewrite proof become invalid.</p>
<p>The record has 8 typeDeps and 153 proofDeps and exactly the standard axioms
<code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>. Evidence comprises
a fresh warning-as-error compile, trustLevel-0 export, target-first 41/41 axiom probe without
<code>sorryAx</code>, and two byte-identical reproduction runs with pin equality. Sixteen actual
Lean negative controls also passed twice byte-identically. No physical clock selection,
measurement validation, independent Nanoda replay, external third-party review, or
whole-repository build is claimed.</p></div></section>
</main><script>
(function(){
var logu=document.getElementById('logu'),f0el=document.getElementById('f0');
var sister=document.getElementById('sister-check');
var presets={'0':0,'1':1,'2':2,'-2':-2,'4':4,'-4':-4,'8':8,'-8':-8};
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){var t=a%b;a=b;b=t;}return a||1;}
function frac(n,d){var g=gcd(n,d);n/=g;d/=g;if(d<0){n=-n;d=-d;}return d===1?String(n):n+'/'+d;}
function exactValues(n,f0){
  if(!Number.isInteger(n)||n%2!==0||Math.abs(n)>8||!Number.isInteger(f0))return null;
  var p=Math.pow(2,Math.abs(n/2));
  return {drec:frac(2*p,p*p+1),sum:frac(f0*(p*p+1),p),num:2*f0};
}
function update(){
  var u=Math.pow(2,Number(logu.value)),f0=Number(f0el.value);
  var sq=Math.sqrt(u),fPlus=f0*sq,fMinus=f0/sq;
  var sum=fPlus+fMinus,num=2*f0,dFreq=num/sum,dU=2*sq/(u+1);
  var delta=dFreq-dU,scale=400/Math.max(sum,num);
  document.getElementById('numerator-bar').setAttribute('width',Math.max(2,num*scale));
  document.getElementById('denominator-bar').setAttribute('width',Math.max(2,sum*scale));
  document.getElementById('numerator-label').textContent='N='+num.toFixed(9)+' > 0: '+(num>0);
  document.getElementById('denominator-label').textContent='S='+sum.toFixed(9)+' > 0: '+(sum>0);
  var x=70+440*dFreq/(dFreq+1);
  document.getElementById('drec-point').setAttribute('cx',x);
  document.getElementById('drec-label').setAttribute('x',Number(x)+12);
  document.getElementById('positive-distance-line').setAttribute('x2',x);
  var lines=['u=f₊/f₋='+u.toFixed(6)+',  f₀='+f0.toFixed(2)+' Hz',
    'f₊='+fPlus.toFixed(9)+',  f₋='+fMinus.toFixed(9),
    'N(Frequenzen)=2f₀='+num.toFixed(9)+' > 0: '+(num>0),
    'S(Frequenzen)=f₊+f₋='+sum.toFixed(9)+' > 0: '+(sum>0),
    'D(Frequenzen)=N/S='+dFreq.toFixed(9)+' > 0: '+(dFreq>0),
    'D(u)=2√u/(u+1)='+dU.toFixed(9)+',  Differenz='+delta.toExponential(3),
    'div_pos: 0<N und 0<S ⇒ 0<D: '+((num>0&&sum>0)===(dFreq>0)),
    'Endpunkt 0 erreicht: '+(dFreq===0)];
  var exact=exactValues(Number(logu.value),f0);
  if(exact)lines.push('exakt: N='+exact.num+', S='+exact.sum+', D='+exact.drec+' > 0');
  document.getElementById('calc').textContent=lines.join(String.fromCharCode(10));
  var sisterOut=document.getElementById('sister-calc');
  sisterOut.hidden=!sister.checked;
  if(sister.checked){
    var gamma=(u+1)/(2*sq),product=dFreq*gamma;
    sisterOut.textContent=['Optional sister check — not used by dRec_pos or the proof player',
      'γ(u)=(u+1)/(2√u)='+gamma.toFixed(9),
      'D·γ='+product.toFixed(12)+',  Residuum D·γ−1='+(product-1).toExponential(3),
      'Externe numerische Schwester-Kontrolle; keine Lean-Ausführung und keine Beweisprämisse: true'].join(String.fromCharCode(10));
  }else sisterOut.textContent='';
}
document.querySelectorAll('[data-preset]').forEach(function(b){
  b.onclick=function(){logu.value=String(presets[b.getAttribute('data-preset')]);f0el.value='10';update();};
});
logu.oninput=update;f0el.oninput=update;sister.onchange=update;
document.querySelector('.proof-player').addEventListener('proofstep',function(e){
  document.getElementById('step-formula').textContent=e.detail.step.getAttribute('data-formula');
});
update();})();
</script></body></html>
"""
    for marker, value in replacements.items():
        page = page.replace(marker, value)
    assert "@@" not in page, "unresolved page marker"
    page = migrate_html(page, ROOT, OUT)
    OUT.write_text(page, encoding="utf-8")
    print("PAGE", OUT, len(page.encode("utf-8")), sha(OUT))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
