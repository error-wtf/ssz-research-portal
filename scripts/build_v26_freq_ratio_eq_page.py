#!/usr/bin/env python3
"""Build the individual ratio_eq page for ratio_eq-a440f61fa6.

The page follows the actual hsum/hnum/hden/rw/field_simp proof. Source,
kernel dependencies, receipt and history are pinned; exact examples and
zero-denominator counterexamples are checked independently.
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
PIN = ROOT / "data/proof-atlas/kernel-exports/ssz_v26_freq_ratio_eq.jsonl"
OUT = ROOT / "proofs/ssz-v26-freq-ratio-eq.html"
EV = "data/proof-atlas/evidence/v26_freq_ratio_eq_b64ceaa0_0bf3722"
RECEIPT_SHA = "d9fefceae6a8f19d423cbb1b614dcbed3b45252a56ad41a4cdeaf729354d0d18"
HISTORY_SHA = "e345c7198809cee9e988c20221c3275bd552dc2af0e776325b49ad3b2d3b3024"
BLOCK_SHA = "e1ed2d95bf6d5fbd513f5667f4cbf4bfb764eba8346ba97b7276501a68bcddd3"
TARGET_BLOCK = [
    "theorem ratio_eq : (1 + betaRec R) / (1 - betaRec R) = R.fPlus / R.fMinus := by",
    "  have hsum : 0 < R.fPlus + R.fMinus := fSum_pos R",
    "  have hnum : 1 + betaRec R = 2 * R.fPlus / (R.fPlus + R.fMinus) := by",
    "    unfold betaRec",
    "    field_simp [ne_of_gt hsum]",
    "    ring",
    "  have hden : 1 - betaRec R = 2 * R.fMinus / (R.fPlus + R.fMinus) := by",
    "    unfold betaRec",
    "    field_simp [ne_of_gt hsum]",
    "    ring",
    "  rw [hnum, hden]",
    "  field_simp [ne_of_gt R.hfMinus, ne_of_gt hsum]",
]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    source_path = REPO / SOURCE_REL
    dep_path = REPO / DEP_REL
    assert sha(source_path) == SOURCE_SHA, "target source hash mismatch"
    assert sha(dep_path) == DEP_SHA, "dependency source hash mismatch"
    source = source_path.read_text(encoding="utf-8")
    assert source.splitlines()[128:140] == TARGET_BLOCK, "target lines 129-140 mismatch"
    records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines()
               if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == "SSZ.V26.Freq.ratio_eq"
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert len(rec["typeDeps"]) == 19 and len(rec["proofDeps"]) == 199
    required = {
        "SSZ.V26.Freq.fSum_pos", "SSZ.V26.Freq.betaRec",
        "SSZ.V26.Freq.RecipDoppler.hfMinus", "ne_of_gt",
        "Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq", "Mathlib.Tactic.Ring.of_eq",
    }
    assert required <= set(rec["proofDeps"]), "required proofDeps missing"
    not_direct = {
        "SSZ.V26.Freq.ratio_eq", "SSZ.V26.Freq.gammaRec", "SSZ.V26.Freq.dRec",
        "SSZ.V26.Freq.RecipDoppler.hf0", "SSZ.V26.Freq.RecipDoppler.hfPlus",
        "SSZ.V26.Freq.RecipDoppler.hprod", "SSZ.V26.Freq.sqrt_fPlus_fMinus",
        "SSZ.V26.Freq.betaRec_lt_one", "SSZ.V26.Freq.neg_one_lt_betaRec",
        "SSZ.V26.Freq.betaRec_mem_Icc", "SSZ.V26.Freq.artanh_betaRec",
    }
    assert not not_direct & set(rec["proofDeps"]), "unexpected direct target proofDep"
    assert sha(ROOT / EV / "receipt.json") == RECEIPT_SHA
    assert sha(ROOT / EV / "history-verification.json") == HISTORY_SHA
    history = json.loads((ROOT / EV / "history-verification.json").read_text(encoding="utf-8"))
    assert history["allByteIdentical"] is True
    assert history["results"][0]["blockSha256"] == BLOCK_SHA
    assert history["results"][0]["blockBytes"] == 459

    # Independent exact-arithmetic checks for every table row.
    expected = {
        1: (Fraction(0), Fraction(1), Fraction(1), Fraction(1)),
        2: (Fraction(1, 3), Fraction(4, 3), Fraction(2, 3), Fraction(2)),
        4: (Fraction(3, 5), Fraction(8, 5), Fraction(2, 5), Fraction(4)),
        Fraction(1, 4): (Fraction(-3, 5), Fraction(2, 5), Fraction(8, 5), Fraction(1, 4)),
        16: (Fraction(15, 17), Fraction(32, 17), Fraction(2, 17), Fraction(16)),
        Fraction(1, 16): (Fraction(-15, 17), Fraction(2, 17), Fraction(32, 17), Fraction(1, 16)),
        256: (Fraction(255, 257), Fraction(512, 257), Fraction(2, 257), Fraction(256)),
        Fraction(1, 256): (Fraction(-255, 257), Fraction(2, 257), Fraction(512, 257), Fraction(1, 256)),
    }
    for u, (beta, num, den, ratio) in expected.items():
        u = Fraction(u)
        assert beta == (u - 1) / (u + 1)
        assert num == 1 + beta == 2 * u / (u + 1)
        assert den == 1 - beta == 2 / (u + 1)
        assert ratio == num / den == u
        assert num > 0 and den > 0 and ratio > 0
    # Actual counterexamples and totalized degeneracy outside the hypotheses.
    def lean_div(n: int, d: int) -> Fraction:
        return Fraction(0) if d == 0 else Fraction(n, d)

    beta_zero_sum = lean_div(2, 0)
    left_zero_sum = lean_div(1 + beta_zero_sum, 1 - beta_zero_sum)
    right_zero_sum = lean_div(1, -1)
    assert beta_zero_sum == 0 and left_zero_sum == 1 and right_zero_sum == -1
    assert left_zero_sum != right_zero_sum
    beta_zero_both = lean_div(0, 0)
    left_zero_both = lean_div(1 + beta_zero_both, 1 - beta_zero_both)
    right_zero_both = lean_div(0, 0)
    assert left_zero_both == 1 and right_zero_both == 0 and left_zero_both != right_zero_both
    beta_zero_minus = lean_div(2, 2)
    left_zero_minus = lean_div(1 + beta_zero_minus, 1 - beta_zero_minus)
    right_zero_minus = lean_div(2, 0)
    assert left_zero_minus == right_zero_minus == 0 and not (0 < 0)

    type_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["proofDeps"])
    replacements = {
        "@@SOURCE_SHA@@": SOURCE_SHA, "@@DEP_SHA@@": DEP_SHA, "@@COMMIT@@": COMMIT,
        "@@SOURCE_REL@@": SOURCE_REL, "@@DEP_REL@@": DEP_REL, "@@EV@@": EV,
        "@@ELABORATED@@": html.escape(rec["elaboratedType"]),
        "@@TYPE_DEPS@@": type_deps, "@@PROOF_DEPS@@": proof_deps,
        "@@TYPE_COUNT@@": str(len(rec["typeDeps"])), "@@PROOF_COUNT@@": str(len(rec["proofDeps"])),
        "@@SOURCE_BYTES@@": str(len(source.encode("utf-8"))), "@@SOURCE_HTML@@": html.escape(source),
        "@@BLOCK_SHA@@": BLOCK_SHA, "@@RECEIPT_SHA@@": RECEIPT_SHA, "@@HISTORY_SHA@@": HISTORY_SHA,
    }
    page = r"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico"><title>ratio_eq – interaktiver Frequenzverhältnis-Beweis</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html">Proof Atlas</a> · <a href="../index.html">Portal-Übersicht</a> · <a href="ssz-v26-freq-betarec-lt-one.html">β&lt;1</a> · <a href="ssz-v26-freq-neg-one-lt-betarec.html">−1&lt;β</a> · <a href="ssz-v26-freq-betarec-mem-ioo.html">β∈(−1,1)</a></nav>
<header id="theorem-detail"><span class="badge">KERNEL_AUDITED · UNBEDINGT IM FORMALEN KONTEXT</span>
<h1><code>SSZ.V26.Freq.ratio_eq</code></h1>
<p class="muted">Eigene Beweisseite · beweise@<code>0bf3722</code> · DynamicReciprocalFrequencyReconstruction.lean:129–140<br>
Quell-SHA-256: <code>@@SOURCE_SHA@@</code></p>
<p><a href="https://github.com/error-wtf/beweise/blob/@@COMMIT@@/@@SOURCE_REL@@#L129-L140">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_ratio_eq.jsonl">Kernel-Export (Pin)</a> · <a href="../@@EV@@/receipt.json">Prüf-Receipt</a> · <a href="../@@EV@@/run1/reproduction.json">Lauf 1</a> · <a href="../@@EV@@/run2/reproduction.json">Lauf 2</a> · <a href="../@@EV@@/history-verification.json">Historienvergleich</a></p></header>

<section class="panel"><h2>1. Exakte Aussage, Voraussetzungen und Definitionen</h2>
<pre>theorem ratio_eq : (1 + betaRec R) / (1 - betaRec R) = R.fPlus / R.fMinus := by
  have hsum : 0 &lt; R.fPlus + R.fMinus := fSum_pos R
  have hnum : 1 + betaRec R = 2 * R.fPlus / (R.fPlus + R.fMinus) := by
    unfold betaRec
    field_simp [ne_of_gt hsum]
    ring
  have hden : 1 - betaRec R = 2 * R.fMinus / (R.fPlus + R.fMinus) := by
    unfold betaRec
    field_simp [ne_of_gt hsum]
    ring
  rw [hnum, hden]
  field_simp [ne_of_gt R.hfMinus, ne_of_gt hsum]</pre>
<p class="formula">Behauptung: (1+β)/(1−β) = f₊/f₋ &nbsp; mit &nbsp; β=(f₊−f₋)/(f₊+f₋).</p>
<p><code>RecipDoppler</code> (Zeilen 35–42) liefert <code>0&lt;fPlus</code>, <code>0&lt;fMinus</code>,
<code>0&lt;f0</code> und <code>fPlus*fMinus=f0^2</code>. <code>betaRec</code> steht in Zeile 47,
<code>fSum_pos</code> in Zeile 58. Der Beweis benötigt für die Algebra tatsächlich nur
<code>S=f₊+f₋≠0</code> und <code>f₋≠0</code>; die positiven Strukturhypothesen liefern beides.
<code>hf0</code>, <code>hprod</code>, Gamma/DRec und die Wurzelidentität sind keine direkten
proofDeps dieses Theorems.</p>
<p><strong>Abhängigkeits-Abgrenzung (Pin-geprüft):</strong> Die 199 proofDeps enthalten direkt
<code>fSum_pos</code>, <code>betaRec</code>, <code>RecipDoppler.hfMinus</code>,
<code>ne_of_gt</code> sowie FieldSimp-/Ring-Komponenten. <code>ratio_eq</code> selbst,
<code>gammaRec</code>, <code>dRec</code>, <code>hf0</code>, <code>hfPlus</code>,
<code>hprod</code>, <code>sqrt_fPlus_fMinus</code>, <code>betaRec_lt_one</code>,
<code>neg_one_lt_betaRec</code>, <code>betaRec_mem_Icc</code> und <code>artanh_betaRec</code>
sind keine direkten proofDeps. hfPlus/hfMinus wirken transitiv über <code>fSum_pos</code>;
hfMinus wird zusätzlich direkt im letzten <code>field_simp</code> benutzt.</p>
<h3>Elaborierter Typ (trustLevel 0)</h3><pre>@@ELABORATED@@</pre>
<table><tr><th>Prüfung</th><th>Evidenz</th></tr>
<tr><td>Frischer Compile</td><td>Zielmodul + direkte Importabhängigkeit, <code>-DwarningAsError=true</code>, Exit 0, <a href="../@@EV@@/run1/compile.log">compile.log</a> mit <code>ENDE 0</code></td></tr>
<tr><td>Kernel/Typ</td><td>19 typeDeps/199 proofDeps und Axiome im <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_ratio_eq.jsonl">Pin</a>, trustLevel 0</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; Ziel-voran-Probe 41/41 ohne <code>sorryAx</code></td></tr>
<tr><td>Reproduktion</td><td>Zwei Invocationen von <a href="../scripts/reproduce_v26_freq_ratio_eq_unit.py">reproduce_v26_freq_ratio_eq_unit.py</a>: sechs Artefakte byte-identisch, Olean-Hashes laut Reports identisch, Record deep-JSON-gleich</td></tr>
<tr><td>Review</td><td>Status in der Kuration; <a href="../data/proof-atlas/review/v26-freq-ratio-eq.md">Schema-2-Review</a> und <a href="../data/proof-atlas/review/v26-freq-ratio-eq-principles.csv">achtzeiliges Goldset</a></td></tr></table></section>

<section id="visualization"><h2>2. Interaktive Veranschaulichung: β und das Frequenzverhältnis</h2><div class="panel">
<p>Setze <span class="formula">u=f₊/f₋&gt;0</span>. Dann gilt unabhängig vom Maßstab f₀:
<span class="formula">β=(u−1)/(u+1)</span>, <span class="formula">1+β=2u/(u+1)</span>,
<span class="formula">1−β=2/(u+1)</span> und daher <span class="formula">(1+β)/(1−β)=u</span>.
Die Anzeige berechnet β und beide Quotienten einmal aus den Frequenzen und einmal aus u.
Die offenen β-Endpunkte sind eine Veranschaulichung, keine Prämisse des Players.</p>
<div class="controls"><label>log₂(u) <input id="logu" type="range" min="-8" max="8" step="1" value="2"></label>
<label>f₀ <input id="f0" type="range" min="1" max="20" step="0.5" value="10"> Hz</label></div>
<div class="controls"><button data-preset="0">u=1</button><button data-preset="1">u=2</button><button data-preset="2">u=4</button>
<button data-preset="-2">u=1/4</button><button data-preset="4">u=16</button><button data-preset="-4">u=1/16</button>
<button data-preset="8">u=256</button><button data-preset="-8">u=1/256</button></div>
<svg viewBox="0 0 560 390" role="img" aria-label="Beta zwischen offenen Endpunkten und positiver Quotient aus eins plus und eins minus beta">
<rect class="plot-background" x="0" y="0" width="560" height="390"/>
<text x="70" y="32" class="label">1+β = 2f₊/(f₊+f₋) &gt; 0</text><line x1="70" y1="45" x2="510" y2="45" stroke="#8ea4c7"/>
<rect id="numerator-bar" x="70" y="52" width="240" height="22" fill="#7ee2a8"/><text id="numerator-label" x="70" y="94" class="label"></text>
<text x="70" y="124" class="label">1−β = 2f₋/(f₊+f₋) &gt; 0</text><line x1="70" y1="137" x2="510" y2="137" stroke="#8ea4c7"/>
<rect id="denominator-bar" x="70" y="144" width="120" height="22" fill="#78dce8"/><text id="denominator-label" x="70" y="186" class="label"></text>
<text x="70" y="218" class="label">β auf (−1,1); Endpunkte offen</text>
<line x1="70" y1="248" x2="510" y2="248" stroke="#8ea4c7" stroke-width="2"/>
<circle id="beta-minus-open" cx="70" cy="248" r="8" fill="#111827" stroke="#ffcc66" stroke-width="3"/>
<circle id="beta-plus-open" cx="510" cy="248" r="8" fill="#111827" stroke="#ffcc66" stroke-width="3"/>
<circle id="beta-point" cx="290" cy="248" r="10" fill="#ff7b72"/><text id="beta-label" x="302" y="228" class="label">β</text>
<text x="52" y="278" class="label">−1</text><text x="500" y="278" class="label">+1</text>
<text x="70" y="312" class="label">(1+β)/(1−β) = f₊/f₋ auf der positiven Halbachse</text>
<line x1="70" y1="348" x2="510" y2="348" stroke="#8ea4c7" stroke-width="2"/>
<line id="positive-distance-line" x1="70" y1="348" x2="290" y2="348" stroke="#7ee2a8" stroke-width="9" stroke-linecap="round"/>
<circle id="zero-bound" cx="70" cy="348" r="9" fill="#111827" stroke="#ffcc66" stroke-width="3"/>
<circle id="ratio-point" cx="290" cy="348" r="10" fill="#ff7b72"/><text id="ratio-label" x="302" y="328" class="label">u</text>
<text x="58" y="380" class="label">0</text><text x="470" y="380" class="label">u&gt;0</text></svg>
<pre id="calc" class="viz-output"></pre>
<p class="small">Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: hsum bereitstellen</span></p>
</div></section>

<section id="proof-player" class="proof-player"><h2>3. Vollständige Herleitung mit Proof Player (5 Schritte)</h2><div class="panel">
<p class="small muted"><strong>Ehrlichkeitsvermerk:</strong> Schritte 2 und 3 fassen jeweils die
drei tatsächlichen Taktiken <code>unfold</code>, <code>field_simp</code> und <code>ring</code>
für die lokale Have-Aussage zusammen. Es werden keine zusätzlichen Lean-Schritte erfunden.</p>
<div class="controls"><button id="prev">◀ Zurück</button><button id="next">Weiter ▶</button><button id="play">Automatisch ▶</button><button id="reset">↺ Neustart</button><button id="fullscreen">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="4" value="0" style="width:100%" aria-label="Beweisschritt">
<article class="step" data-formula="Schritt 1: hsum – 0 &lt; f₊+f₋ aus fSum_pos"><h3>1. Nennerpositivität bereitstellen</h3>
<p class="formula">S=f₊+f₋ &gt; 0</p><p><code>fSum_pos R</code> ist <code>add_pos R.hfPlus R.hfMinus</code>.
Damit ist <code>S≠0</code> für beide folgenden <code>field_simp</code>-Aufrufe gesichert.</p>
<pre>have hsum : 0 &lt; R.fPlus + R.fMinus := fSum_pos R</pre></article>
<article class="step" data-formula="Schritt 2: hnum – 1+β = 2f₊/(f₊+f₋)"><h3>2. Zähleridentität herleiten</h3>
<p class="formula">1+β = 1+(f₊−f₋)/S = 2f₊/S</p><p><code>unfold betaRec</code> entfaltet die Definition;
<code>field_simp [ne_of_gt hsum]</code> beseitigt den Nenner unter der nachgewiesenen
Ungleichung, <code>ring</code> schließt die Polynomialidentität.</p>
<pre>have hnum : 1 + betaRec R = 2 * R.fPlus / (R.fPlus + R.fMinus) := by
  unfold betaRec
  field_simp [ne_of_gt hsum]
  ring</pre></article>
<article class="step" data-formula="Schritt 3: hden – 1−β = 2f₋/(f₊+f₋)"><h3>3. Nenneridentität herleiten</h3>
<p class="formula">1−β = 1−(f₊−f₋)/S = 2f₋/S</p><p>Dieselben drei tatsächlichen Taktiken werden
auf die zweite lokale Have-Aussage angewendet. Das Vorzeichen wird dabei nicht übersprungen:</p>
<pre>have hden : 1 - betaRec R = 2 * R.fMinus / (R.fPlus + R.fMinus) := by
  unfold betaRec
  field_simp [ne_of_gt hsum]
  ring</pre></article>
<article class="step" data-formula="Schritt 4: rw [hnum, hden] – beide Identitäten einsetzen"><h3>4. Beide Identitäten einsetzen</h3>
<p class="formula">(2f₊/S)/(2f₋/S) = f₊/f₋</p><p><code>rw [hnum, hden]</code> ersetzt ausschließlich
<code>1+β</code> und <code>1−β</code> durch die gerade hergeleiteten Quotienten.</p>
<pre>rw [hnum, hden]</pre></article>
<article class="step" data-formula="Schritt 5: field_simp [hfMinus, hsum] – Kürzen geschlossen"><h3>5. Mit den beiden Nichtnull-Bedingungen kürzen</h3>
<p class="formula">(2f₊/S)/(2f₋/S) = f₊/f₋ &nbsp; für &nbsp; S≠0, f₋≠0</p>
<p>Das abschließende <code>field_simp</code> erhält <code>ne_of_gt R.hfMinus</code> und
<code>ne_of_gt hsum</code>. Genau diese beiden Bedingungen werden gebraucht; eine
Gamma-, DRec-, Wurzel- oder Rapiditätsaussage wird nicht hinzugezogen.</p>
<pre>field_simp [ne_of_gt R.hfMinus, ne_of_gt hsum]</pre></article>
</div></section>

<section><h2>4. Berechenbare Beispiele (exakt)</h2><div class="panel">
<table><tr><th>u=f₊/f₋</th><th>β=(u−1)/(u+1)</th><th>1+β</th><th>1−β</th><th>(1+β)/(1−β)</th><th>f₊/f₋</th></tr>
<tr><td>1</td><td>0</td><td>1</td><td>1</td><td><strong>1</strong></td><td>1</td></tr>
<tr><td>2</td><td>1/3</td><td>4/3</td><td>2/3</td><td><strong>2</strong></td><td>2</td></tr>
<tr><td>4</td><td>3/5</td><td>8/5</td><td>2/5</td><td><strong>4</strong></td><td>4</td></tr>
<tr><td>1/4</td><td>−3/5</td><td>2/5</td><td>8/5</td><td><strong>1/4</strong></td><td>1/4</td></tr>
<tr><td>16</td><td>15/17</td><td>32/17</td><td>2/17</td><td><strong>16</strong></td><td>16</td></tr>
<tr><td>1/16</td><td>−15/17</td><td>2/17</td><td>32/17</td><td><strong>1/16</strong></td><td>1/16</td></tr>
<tr><td>256</td><td>255/257</td><td>512/257</td><td>2/257</td><td><strong>256</strong></td><td>256</td></tr>
<tr><td>1/256</td><td>−255/257</td><td>2/257</td><td>512/257</td><td><strong>1/256</strong></td><td>1/256</td></tr></table>
<p class="small">Alle Zeilen erfüllen 1+β&gt;0, 1−β&gt;0 und die Gleichheit exakt.
Die Presets reproduzieren β, beide Summanden und das Verhältnis rational; der f₀-Slider
zeigt zusätzlich die Invarianz unter gemeinsamer Skalierung der Frequenzen.</p></div></section>

<section><h2>5. Grenzfälle, Gegenbeispiele und Totalisierung</h2><div class="grid">
<div class="panel"><h3>Grenzfälle im zulässigen Bereich</h3><ul>
<li><code>u=1</code>: β=0 und beide Seiten sind 1.</li>
<li><code>u→∞</code>: β→1 von unten, 1−β→0⁺ und das Verhältnis →∞.</li>
<li><code>u→0⁺</code>: β→−1 von oben, 1+β→0⁺ und das Verhältnis →0⁺;
für endliches positives u wird 0 nicht erreicht.</li>
<li>Die separaten Seiten zu <a href="ssz-v26-freq-betarec-lt-one.html">β&lt;1</a>,
<a href="ssz-v26-freq-neg-one-lt-betarec.html">−1&lt;β</a> und
<a href="ssz-v26-freq-betarec-mem-ioo.html">β∈(−1,1)</a> sind nicht proofDeps dieses Beweises.</li></ul></div>
<div class="panel"><h3>Gegenbeispiele und degenerierte Nullfälle</h3><ul>
<li>f₊=1, f₋=−1: S=0. Lean totalisiert β=2/0=0; links steht 1, rechts −1.
Die Gleichheit ist falsch; <code>hsum</code> und <code>hfMinus</code> sind verletzt.</li>
<li>f₊=f₋=0: β=0/0=0, links 1, rechts 0/0=0. Auch hier ist die Gleichheit falsch.</li>
<li><strong>Wichtige Unterscheidung:</strong> f₊=2, f₋=0 ergibt β=1 und auf beiden
Seiten totalisierte 0. Die Gleichheit 0=0 gilt zufällig, aber der gezeigte
<code>field_simp</code>-Beweis ist ohne <code>hfMinus</code> nicht gültig.
Das ist <strong>kein</strong> Gegenbeispiel zur Gleichheit, sondern ein degenerierter
Fall, den Totalisierung maskieren kann.</li></ul></div></div>
<p class="small"><strong>Formale Negativkontrollen:</strong> 17 benannte
<code>Theorem</code>-Deklarationen kompilieren die exakten Presets, hnum/hden und die
Nullfälle tatsächlich: <a href="../@@EV@@/negative-controls/NegativeControls.lean">NegativeControls.lean</a>,
<a href="../@@EV@@/negative-controls/run1/compile.log">Compile- und Axiomlog</a> und
<a href="../@@EV@@/negative-controls/run1/reproduction.json">Report</a>. Zwei Läufe sind
byte-identisch, 17/17 Axiomzeilen ohne <code>sorryAx</code>, Exit 0/0/0. Der erste
Kontrollversuch ohne reelle Typannotationen inferierte <code>Nat</code> statt <code>ℝ</code>
und bleibt unter <a href="../@@EV@@/negative-controls/failed-run1-nat-inference/compile.log">failed-run1-nat-inference</a>
sichtbar; nur die Kontroll-Aussagen wurden typannotiert, Zielquelle und Ziel-Fixed-Inputs
blieben unverändert.</p></section>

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
Das Zieltheorem steht in Zeilen 129–140; <code>betaRec</code> in Zeile 47 und
<code>fSum_pos</code> in Zeile 58.</p>
<details><summary>Gesamte Quelle anzeigen</summary><pre>@@SOURCE_HTML@@</pre></details></div></section>

<section><h2>8. Wissenschaftliche Bedeutung, Gültigkeitsgrenzen und Historie</h2><div class="panel">
<p>Die Identität verbindet den rekonstruierten Geschwindigkeitsparameter β direkt mit dem
Frequenzverhältnis f₊/f₋. Sie ist eine algebraische Umformung unter der RecipDoppler-Struktur,
kein unabhängiger Nachweis dieser Struktur und keine empirische Bestätigung einer Uhr oder
Messanordnung.</p>
<p><strong>Gültigkeitsgrenzen:</strong> Der formale Beweis benötigt die Nichtnull-Bedingungen
für S und f₋. Die Nullfälle zeigen, warum Leans totalisierte Division beim Interpretieren
degenerierter Gleichungen vorsichtig zu lesen ist. Aus der Identität allein folgen
keine physikalische Selektion von β, Rapidität oder Eigenzeit.</p>
<p><strong>Historie:</strong> Zeilen 129–140 sind in <code>e033990af3ba34e1dca1d2f21a4570ee6141f190</code>,
<code>2dc7467bae070633b8525f39697ec8c4ab312c8d</code> und HEAD
<code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code> byte-identisch (459 Bytes,
Block-SHA-256 <code>@@BLOCK_SHA@@</code>), direkt per <code>git show</code> verglichen:
<a href="../@@EV@@/history-verification.json">history-verification.json</a>.
Die vollständige ältere Datei e033990 ist kürzer; die Gleichheit bezieht sich ausdrücklich
nur auf den Zielblock. Snapshots liegen unter <a href="../@@EV@@/history/README.md">history/</a>;
Git-Herkunft bleibt Coordinator-Evidenz. Receipt-SHA-256 <code>@@RECEIPT_SHA@@</code>,
Historien-SHA-256 <code>@@HISTORY_SHA@@</code>. Keine allgemeine Versionsunabhängigkeit
darüber hinaus; dies ist die erste individuelle Kuration dieser Deklaration.</p></div></section>

<section><h2>9. English version</h2><div class="panel">
<h3>Statement and derivation</h3><p>For every <code>RecipDoppler</code> structure,
<code>β=(fPlus−fMinus)/(fPlus+fMinus)</code> satisfies
<strong>(1+β)/(1−β)=fPlus/fMinus</strong>. The proof first establishes
<code>hsum: 0&lt;fPlus+fMinus</code>, then derives
<code>1+β=2fPlus/(fPlus+fMinus)</code> and
<code>1−β=2fMinus/(fPlus+fMinus)</code> by <code>unfold betaRec</code>,
<code>field_simp [ne_of_gt hsum]</code> and <code>ring</code>. After
<code>rw [hnum, hden]</code>, the final <code>field_simp</code> uses
<code>ne_of_gt R.hfMinus</code> and <code>ne_of_gt hsum</code>.</p>
<h3>Interactive meaning and exact examples</h3><p>With u=fPlus/fMinus&gt;0,
<code>β=(u−1)/(u+1)</code>, hence <code>(1+β)/(1−β)=u</code>. At u=2,
β=1/3, 1+β=4/3, 1−β=2/3 and the ratio is 2. At u=4, β=3/5 and the ratio is 4;
at u=1/4, β=−3/5 and the ratio is 1/4. u=16 gives β=15/17 and ratio 16;
u=256 gives β=255/257 and ratio 256, with reciprocal values for 1/u.
The f0 slider demonstrates scale invariance.</p>
<h3>Counterexamples and scope</h3><p>For fPlus=1 and fMinus=−1, the sum is zero;
Lean's totalized division makes β=0, but the left side is 1 and the right side −1,
so the equality is false. For fPlus=fMinus=0 it is also false. For fPlus=2 and
fMinus=0, totalization can make both sides zero, but the displayed field_simp proof
is invalid without hfMinus; this is a degenerate masked case, not a counterexample
to the equality.</p>
<p>The record has 19 typeDeps and 199 proofDeps and exactly the standard axioms
<code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>. Evidence comprises
a fresh warning-as-error compile, trustLevel-0 export, target-first 41/41 axiom probe without
<code>sorryAx</code>, and two byte-identical reproduction runs with pin equality. Seventeen actual
Lean negative controls also passed twice byte-identically. No physical clock selection,
measurement validation, independent Nanoda replay, external third-party review, or
whole-repository build is claimed.</p></div></section>
</main><script>
(function(){
var logu=document.getElementById('logu'),f0el=document.getElementById('f0');
var presets={'0':0,'1':1,'2':2,'-2':-2,'4':4,'-4':-4,'8':8,'-8':-8};
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){var t=a%b;a=b;b=t;}return a||1;}
function frac(n,d){var g=gcd(n,d);n/=g;d/=g;if(d<0){n=-n;d=-d;}return d===1?String(n):n+'/'+d;}
function exactValues(n){
  if(!Number.isInteger(n)||Math.abs(n)>8)return null;
  var p=n>=0?Math.pow(2,n):1,q=n>=0?1:Math.pow(2,-n),s=p+q;
  return {beta:frac(p-q,s),num:frac(2*p,s),den:frac(2*q,s),ratio:frac(p,q)};
}
function update(){
  var u=Math.pow(2,Number(logu.value)),f0=Number(f0el.value);
  var sq=Math.sqrt(u),fPlus=f0*sq,fMinus=f0/sq,sum=fPlus+fMinus;
  var beta=(fPlus-fMinus)/sum,num=1+beta,den=1-beta;
  var ratioFreq=num/den,ratioDirect=fPlus/fMinus,delta=ratioFreq-u;
  var scale=400/Math.max(num,den);
  document.getElementById('numerator-bar').setAttribute('width',Math.max(2,num*scale));
  document.getElementById('denominator-bar').setAttribute('width',Math.max(2,den*scale));
  document.getElementById('numerator-label').textContent='1+β='+num.toFixed(9)+' > 0: '+(num>0);
  document.getElementById('denominator-label').textContent='1−β='+den.toFixed(9)+' > 0: '+(den>0);
  var bx=70+440*(beta+1)/2;
  document.getElementById('beta-point').setAttribute('cx',bx);
  document.getElementById('beta-label').setAttribute('x',Number(bx)+12);
  var x=70+440*ratioFreq/(ratioFreq+1);
  document.getElementById('ratio-point').setAttribute('cx',x);
  document.getElementById('ratio-label').setAttribute('x',Number(x)+12);
  document.getElementById('positive-distance-line').setAttribute('x2',x);
  var lines=['u=f₊/f₋='+u.toFixed(6)+',  f₀='+f0.toFixed(2)+' Hz',
    'f₊='+fPlus.toFixed(9)+',  f₋='+fMinus.toFixed(9)+',  S='+sum.toFixed(9),
    'β(Frequenzen)=(f₊−f₋)/S='+beta.toFixed(9)+',  β(u)=(u−1)/(u+1)='+(u-1)/(u+1),
    '1+β='+num.toFixed(9)+' > 0: '+(num>0)+',  1−β='+den.toFixed(9)+' > 0: '+(den>0),
    '(1+β)/(1−β)(Frequenzen)='+ratioFreq.toFixed(9),
    'f₊/f₋(direkt)='+ratioDirect.toFixed(9)+',  u='+u.toFixed(9)+',  Differenz='+delta.toExponential(3),
    'Gleichheit numerisch: '+(Math.abs(ratioFreq-ratioDirect)<1e-9&&Math.abs(ratioFreq-u)<1e-9),
    'Endpunkt ratio=0 erreicht: '+(ratioFreq===0)];
  var exact=exactValues(Number(logu.value));
  if(exact)lines.push('exakt: β='+exact.beta+', 1+β='+exact.num+', 1−β='+exact.den+', ratio='+exact.ratio);
  document.getElementById('calc').textContent=lines.join(String.fromCharCode(10));
}
document.querySelectorAll('[data-preset]').forEach(function(b){
  b.onclick=function(){logu.value=String(presets[b.getAttribute('data-preset')]);f0el.value='10';update();};
});
logu.oninput=update;f0el.oninput=update;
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
