#!/usr/bin/env python3
"""Build the individual closed-interval proof page for betarec_mem_Icc-372d6da640.

The authored page distinguishes Set.Ioo from Set.Icc and follows the actual
one-term inclusion proof. Source, kernel record, receipt, history and negative
controls are pinned; exact examples and counterexamples are checked independently.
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
PIN = ROOT / "data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_mem_icc.jsonl"
OUT = ROOT / "proofs/ssz-v26-freq-betarec-mem-icc.html"
EV = "data/proof-atlas/evidence/v26_freq_betarec_mem_icc_b64ceaa0_0bf3722"
RECEIPT_SHA = "2b696e912330546af5cc720ebf64646ca5da24b454bf620357e67343e47463f6"
HISTORY_SHA = "4678deb2a20e71eb0354da39f97fdba923e829530ab1e84705a50f123b4bc2fe"
BLOCK_SHA = "c8adc845ea9f5e26b7b4db196619478f4ae6ead8b93d08e62ef29a78f30489e2"
CONTROLS_SHA = "4cfaaffc0bfb20c202497389a67972dbbc48a0fd2105123506c48a1a817d7e9a"
TARGET_BLOCK = [
    "theorem betaRec_mem_Icc : betaRec R ∈ Set.Icc (-1 : ℝ) 1 :=",
    "  Set.Ioo_subset_Icc_self (betaRec_mem_Ioo R)",
]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    source_path = REPO / SOURCE_REL
    dep_path = REPO / DEP_REL
    assert sha(source_path) == SOURCE_SHA, "target source hash mismatch"
    assert sha(dep_path) == DEP_SHA, "dependency source hash mismatch"
    source = source_path.read_text(encoding="utf-8")
    assert source.splitlines()[75:77] == TARGET_BLOCK, "target lines 76-77 mismatch"
    records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines()
               if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == "SSZ.V26.Freq.betaRec_mem_Icc"
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert rec["elaboratedType"] == "∀ (R : SSZ.V26.Freq.RecipDoppler), Set.instMembership.mem (Set.Icc (-1) 1) (SSZ.V26.Freq.betaRec R)"
    assert len(rec["typeDeps"]) == 13 and len(rec["proofDeps"]) == 11
    required = {"Set.Ioo_subset_Icc_self", "SSZ.V26.Freq.betaRec_mem_Ioo", "SSZ.V26.Freq.betaRec"}
    assert required <= set(rec["proofDeps"]), "required proofDeps missing"
    not_direct = {
        "SSZ.V26.Freq.betaRec_mem_Icc", "SSZ.V26.Freq.neg_one_lt_betaRec",
        "SSZ.V26.Freq.betaRec_lt_one", "SSZ.V26.Freq.ratio_eq",
        "SSZ.V26.Freq.artanh_betaRec", "SSZ.V26.Freq.RecipDoppler.hfPlus",
        "SSZ.V26.Freq.RecipDoppler.hfMinus", "SSZ.V26.Freq.RecipDoppler.hf0",
        "SSZ.V26.Freq.RecipDoppler.hprod", "SSZ.V26.Freq.fSum_pos",
    }
    assert not not_direct & set(rec["proofDeps"]), "unexpected direct target proofDep"
    assert sha(ROOT / EV / "receipt.json") == RECEIPT_SHA
    assert sha(ROOT / EV / "history-verification.json") == HISTORY_SHA
    history = json.loads((ROOT / EV / "history-verification.json").read_text(encoding="utf-8"))
    assert history["allTargetBlocksByteIdentical"] is True and len(history["results"]) == 3
    assert history["allSourceFilesByteIdentical"] is False
    assert all(item["blockSha256"] == BLOCK_SHA and item["blockBytes"] == 110
               and item["targetBlockByteIdenticalToE033990"] is True
               for item in history["results"])
    assert [item["sourceFileByteIdenticalToE033990"] for item in history["results"]] == [True, False, False]
    controls = json.loads((ROOT / EV / "negative-controls/run1/reproduction.json").read_text())
    assert sha(ROOT / EV / "negative-controls/run1/reproduction.json") == CONTROLS_SHA
    assert controls["ok"] and controls["noSorryAx"] and len(controls["examples"]) == 22
    controls_source = (ROOT / EV / "negative-controls/NegativeControls.lean").read_text()
    assert "betaRec_mem_Icc" not in controls_source and "betaRec_mem_Ioo" not in controls_source

    # Independent exact arithmetic for all authored presets and endpoint distinctions.
    def beta(u: Fraction) -> Fraction:
        return (u - 1) / (u + 1)

    expected = {
        Fraction(1): (Fraction(0), Fraction(1), Fraction(1)),
        Fraction(2): (Fraction(1, 3), Fraction(4, 3), Fraction(2, 3)),
        Fraction(4): (Fraction(3, 5), Fraction(8, 5), Fraction(2, 5)),
        Fraction(1, 4): (Fraction(-3, 5), Fraction(2, 5), Fraction(8, 5)),
        Fraction(16): (Fraction(15, 17), Fraction(32, 17), Fraction(2, 17)),
        Fraction(1, 16): (Fraction(-15, 17), Fraction(2, 17), Fraction(32, 17)),
        Fraction(256): (Fraction(255, 257), Fraction(512, 257), Fraction(2, 257)),
        Fraction(1, 256): (Fraction(-255, 257), Fraction(2, 257), Fraction(512, 257)),
    }
    for u, (want, lower, upper) in expected.items():
        got = beta(u)
        assert got == want and got + 1 == lower and 1 - got == upper
        assert -1 < got < 1 and -1 <= got <= 1
        assert beta(1 / u) == -got
    for endpoint in (Fraction(-1), Fraction(1)):
        assert -1 <= endpoint <= 1 and not (-1 < endpoint < 1)
    assert not (-1 <= Fraction(3) <= 1) and not (-1 <= Fraction(-3) <= 1)
    assert Fraction(2 - (-1), 2 + (-1)) == 3
    assert Fraction(-1 - 2, -1 + 2) == -3
    lean_totalized_zero = Fraction(0)  # Lean: (1-(-1))/(1+(-1)) = 2/0 = 0
    assert -1 < lean_totalized_zero < 1  # degenerated membership, not a structure instance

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
        "@@CONTROLS_SHA@@": CONTROLS_SHA,
    }
    page = r"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico"><title>betaRec_mem_Icc – offenes Ioo zu geschlossenem Icc</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html">Proof Atlas</a> · <a href="../index.html">Portal-Übersicht</a> · <a href="ssz-v26-freq-betarec-mem-ioo.html">β∈Ioo</a> · <a href="ssz-v26-freq-betarec-lt-one.html">β&lt;1</a> · <a href="ssz-v26-freq-neg-one-lt-betarec.html">−1&lt;β</a> · <a href="ssz-v26-freq-ratio-eq.html">ratio_eq</a></nav>
<header id="theorem-detail"><span class="badge">KERNEL_AUDITED · UNBEDINGT IM FORMALEN KONTEXT</span>
<h1><code>SSZ.V26.Freq.betaRec_mem_Icc</code></h1>
<p class="muted">Eigene Beweisseite · beweise@<code>0bf3722</code> · DynamicReciprocalFrequencyReconstruction.lean:76–77<br>
Quell-SHA-256: <code>@@SOURCE_SHA@@</code></p>
<p><a href="https://github.com/error-wtf/beweise/blob/@@COMMIT@@/@@SOURCE_REL@@#L76-L77">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_mem_icc.jsonl">Kernel-Export (Pin)</a> · <a href="../@@EV@@/receipt.json">Prüf-Receipt</a> · <a href="../@@EV@@/run1/reproduction.json">Lauf 1</a> · <a href="../@@EV@@/run2/reproduction.json">Lauf 2</a> · <a href="../@@EV@@/history-verification.json">Historienvergleich</a></p></header>

<section class="panel"><h2>1. Exakte Aussage, Voraussetzungen und Definitionen</h2>
<pre>theorem betaRec_mem_Icc : betaRec R ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (betaRec_mem_Ioo R)</pre>
<p class="formula">Behauptung: β ∈ [−1,1] &nbsp; mit &nbsp; β=(f₊−f₋)/(f₊+f₋).</p>
<p><code>Set.Icc a b</code> ist das <strong>geschlossene</strong> Intervall [a,b]: Mitgliedschaft
bedeutet <code>a ≤ x ∧ x ≤ b</code>. Davon zu unterscheiden ist <code>Set.Ioo a b</code>,
das offene Intervall (a,b) mit <code>a &lt; x ∧ x &lt; b</code>. Das Ziel schwächt also die
vorhandene offene Mitgliedschaft nur mengentheoretisch ab; es beweist nicht, dass β einen
Endpunkt annimmt.</p>
<p><code>RecipDoppler</code> (Zeilen 35–42) liefert <code>0&lt;fPlus</code>, <code>0&lt;fMinus</code>,
<code>0&lt;f0</code> und <code>fPlus*fMinus=f0^2</code>. <code>betaRec</code> steht in Zeile 47.
Die unmittelbare Prämisse ist <code>betaRec_mem_Ioo</code> in Zeilen 73–74:</p>
<pre>theorem betaRec_mem_Ioo : betaRec R ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨neg_one_lt_betaRec R, betaRec_lt_one R⟩</pre>
<p>Der Zielterm wendet darauf genau <code>Set.Ioo_subset_Icc_self</code> an. Die beiden
Schrankenbeweise werden hier nicht erneut als Taktiken des Ziels ausgegeben; sie sind über
die verlinkte <a href="ssz-v26-freq-betarec-mem-ioo.html">Ioo-Einzelseite</a> separat kuratiert.</p>
<p><strong>Abhängigkeits-Abgrenzung (Pin-geprüft):</strong> Die 11 proofDeps enthalten direkt
<code>Set.Ioo_subset_Icc_self</code>, <code>betaRec_mem_Ioo</code>, <code>betaRec</code> sowie
Struktur-/Ordnungs- und Konstantenkomponenten. <code>neg_one_lt_betaRec</code> und
<code>betaRec_lt_one</code> wirken nur transitiv über <code>betaRec_mem_Ioo</code> und sind
keine direkten proofDeps. Ebenso wenig direkt sind <code>ratio_eq</code>,
<code>artanh_betaRec</code>, <code>betaRec_mem_Icc</code> selbst, <code>hfPlus</code>,
<code>hfMinus</code>, <code>hf0</code>, <code>hprod</code> und <code>fSum_pos</code>.</p>
<h3>Elaborierter Typ (trustLevel 0)</h3><pre>@@ELABORATED@@</pre>
<table><tr><th>Prüfung</th><th>Evidenz</th></tr>
<tr><td>Frischer Compile</td><td>Zielmodul + direkte Importabhängigkeit, <code>-DwarningAsError=true</code>, Exit 0, <a href="../@@EV@@/run1/compile.log">compile.log</a> mit <code>ENDE 0</code></td></tr>
<tr><td>Kernel/Typ</td><td>13 typeDeps/11 proofDeps und Axiome im <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_mem_icc.jsonl">Pin</a>, trustLevel 0</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; Ziel-voran-Probe 41/41 ohne <code>sorryAx</code></td></tr>
<tr><td>Reproduktion</td><td>Zwei Invocationen von <a href="../scripts/reproduce_v26_freq_betarec_mem_icc_unit.py">reproduce_v26_freq_betarec_mem_icc_unit.py</a>: sechs Artefakte byte-identisch, Olean-Hashes laut Reports identisch, Record deep-JSON-gleich</td></tr>
<tr><td>Negativkontrollen</td><td>22 unabhängige Lean-Beispiele in zwei byte-identischen Läufen: <a href="../@@EV@@/negative-controls/NegativeControls.lean">Quelle</a> und <a href="../@@EV@@/negative-controls/run1/reproduction.json">Report</a></td></tr>
<tr><td>Review</td><td>Status in der Kuration; <a href="../data/proof-atlas/review/v26-freq-betarec-mem-icc.md">Schema-2-Review</a> und <a href="../data/proof-atlas/review/v26-freq-betarec-mem-icc-principles.csv">achtzeiliges Goldset</a></td></tr></table></section>

<section id="visualization"><h2>2. Interaktive Veranschaulichung: Ioo offen, Icc geschlossen</h2><div class="panel">
<p>Für <span class="formula">u=f₊/f₋&gt;0</span> gilt <span class="formula">β=(u−1)/(u+1)</span>.
Die obere Spur zeigt das offene <strong>Ioo</strong> mit leeren Endpunktkreisen, die untere
das geschlossene <strong>Icc</strong> mit ausgefüllten Endpunktkreisen. Die Presets berechnen
beide Mitgliedschaften aus demselben β. Die zusätzlichen Endpunkt- und Gegenbeispielknöpfe sind
explizite semantische Tests: Ein manuell gesetzter Endpunkt wird <strong>nicht</strong> als durch
ein endliches positives u erreichbar ausgegeben.</p>
<div class="controls"><label>log₂(u) <input id="logu" type="range" min="-8" max="8" step="1" value="2"></label>
<label>f₀ <input id="f0" type="range" min="1" max="20" step="0.5" value="10"> Hz</label></div>
<div class="controls"><button data-preset="0">u=1</button><button data-preset="1">u=2</button><button data-preset="2">u=4</button>
<button data-preset="-2">u=1/4</button><button data-preset="4">u=16</button><button data-preset="-4">u=1/16</button>
<button data-preset="8">u=256</button><button data-preset="-8">u=1/256</button></div>
<div class="controls"><button data-endpoint="-1">Endpunkt β=−1 testen</button><button data-endpoint="1">Endpunkt β=+1 testen</button>
<button data-counterexample="upper">Gegenbeispiel β=3</button><button data-counterexample="lower">Gegenbeispiel β=−3</button>
<button data-counterexample="zero">Totaldivision 2/0</button></div>
<svg viewBox="0 0 560 310" role="img" aria-label="Offenes Ioo und geschlossenes Icc mit beta-Punkten und Endpunktmarken">
<text x="70" y="30" class="label">Ioo (−1,1): Endpunkte ausgeschlossen</text>
<line x1="70" y1="70" x2="510" y2="70" stroke="#8ea4c7" stroke-width="2"/>
<line id="ioo-interval-line" x1="70" y1="70" x2="510" y2="70" stroke="#78dce8" stroke-width="8" stroke-linecap="round"/>
<circle id="ioo-lower-open" cx="70" cy="70" r="9" fill="#111827" stroke="#ffcc66" stroke-width="3"/>
<circle id="ioo-upper-open" cx="510" cy="70" r="9" fill="#111827" stroke="#ffcc66" stroke-width="3"/>
<circle id="ioo-beta-point" cx="422" cy="70" r="10" fill="#ff7b72"/><text id="ioo-beta-label" x="434" y="50" class="label">β</text>
<text x="52" y="100" class="label">−1</text><text x="500" y="100" class="label">+1</text>
<text x="70" y="142" class="label">Icc [−1,1]: Endpunkte eingeschlossen</text>
<line x1="70" y1="182" x2="510" y2="182" stroke="#8ea4c7" stroke-width="2"/>
<line id="icc-interval-line" x1="70" y1="182" x2="510" y2="182" stroke="#7ee2a8" stroke-width="8" stroke-linecap="round"/>
<circle id="icc-lower-closed" cx="70" cy="182" r="9" fill="#ffcc66" stroke="#ffcc66" stroke-width="3"/>
<circle id="icc-upper-closed" cx="510" cy="182" r="9" fill="#ffcc66" stroke="#ffcc66" stroke-width="3"/>
<circle id="icc-beta-point" cx="422" cy="182" r="10" fill="#ff7b72"/><text id="icc-beta-label" x="434" y="162" class="label">β</text>
<text x="52" y="212" class="label">−1</text><text x="500" y="212" class="label">+1</text>
<text id="membership-label" x="70" y="260" class="label">Ioo: true · Icc: true · Ioo⊆Icc</text>
<text x="70" y="290" class="label">Dieselbe β-Position, verschiedene Endpunktsemantik</text></svg>
<pre id="calc" class="viz-output"></pre>
<p class="small">Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: offene Prämisse betaRec_mem_Ioo</span></p>
</div></section>

<section id="proof-player" class="proof-player"><h2>3. Herleitung mit Proof Player (3 Schritte)</h2><div class="panel">
<p class="small muted"><strong>Ehrlichkeitsvermerk:</strong> Das Ziel ist ein einzeiliger Term,
keine Taktikfolge. Der Player trennt didaktisch Prämisse, allgemeine Intervallinklusion und
Anwendung. Er erfindet keine zusätzlichen formalen Schritte und beweist die beiden Schranken
nicht erneut.</p>
<div class="controls"><button id="prev">◀ Zurück</button><button id="next">Weiter ▶</button><button id="play">Automatisch ▶</button><button id="reset">↺ Neustart</button><button id="fullscreen">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="2" value="0" style="width:100%" aria-label="Beweisschritt">
<article class="step" data-formula="Schritt 1: betaRec_mem_Ioo liefert die offene Prämisse"><h3>1. Offene Mitgliedschaft als Prämisse</h3>
<p class="formula">β ∈ Ioo(−1,1) &nbsp; bedeutet &nbsp; −1&lt;β ∧ β&lt;1</p>
<p><code>betaRec_mem_Ioo R</code> ist bereits ein eigenständiges Theorem. Sein Term kombiniert
<code>neg_one_lt_betaRec R</code> und <code>betaRec_lt_one R</code>. Diese beiden Namen sind
eben deshalb nicht direkte proofDeps des vorliegenden Icc-Zielrecords.</p>
<pre>theorem betaRec_mem_Ioo : betaRec R ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨neg_one_lt_betaRec R, betaRec_lt_one R⟩</pre></article>
<article class="step" data-formula="Schritt 2: Set.Ioo_subset_Icc_self – offene Menge liegt in abgeschlossener Menge"><h3>2. Allgemeine Intervallinklusion</h3>
<p class="formula">Ioo(a,b) ⊆ Icc(a,b) &nbsp; denn &nbsp; a&lt;x&lt;b ⇒ a≤x≤b</p>
<p><code>Set.Ioo_subset_Icc_self</code> ist genau die mengentheoretische Abschwächung von strikten
zu nichtstrikten Ungleichungen. Die geschlossenen Endpunktkreise bedeuten nur, dass die Zielmenge
sie enthält; sie behaupten nicht, dass das aktuelle β dort liegt.</p>
<pre>Set.Ioo_subset_Icc_self</pre></article>
<article class="step" data-formula="Schritt 3: Anwendung auf betaRec_mem_Ioo schließt betaRec_mem_Icc"><h3>3. Anwendung auf die konkrete Prämisse</h3>
<p class="formula">β∈Ioo(−1,1) &nbsp; ⇒ &nbsp; β∈Icc(−1,1)</p>
<p>Der vollständige Originalterm appliziert die Inklusion genau einmal auf
<code>betaRec_mem_Ioo R</code>. Damit ist die Herleitung geschlossen, ohne <code>ratio_eq</code>,
<code>artanh_betaRec</code> oder eine erneute Positivitätsableitung hinzuzuziehen.</p>
<pre>theorem betaRec_mem_Icc : betaRec R ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (betaRec_mem_Ioo R)</pre></article>
</div></section>

<section><h2>4. Berechenbare Beispiele (exakt)</h2><div class="panel">
<table><tr><th>u</th><th>f₀</th><th>f₊</th><th>f₋</th><th>β</th><th>β+1</th><th>1−β</th><th>Ioo</th><th>Icc</th></tr>
<tr><td>1</td><td>10</td><td>10</td><td>10</td><td>0</td><td>1</td><td>1</td><td>true</td><td>true</td></tr>
<tr><td>2</td><td>10</td><td>10√2</td><td>5√2</td><td>1/3</td><td>4/3</td><td>2/3</td><td>true</td><td>true</td></tr>
<tr><td>4</td><td>10</td><td>20</td><td>5</td><td>3/5</td><td>8/5</td><td>2/5</td><td>true</td><td>true</td></tr>
<tr><td>1/4</td><td>10</td><td>5</td><td>20</td><td>−3/5</td><td>2/5</td><td>8/5</td><td>true</td><td>true</td></tr>
<tr><td>16</td><td>10</td><td>40</td><td>5/2</td><td>15/17</td><td>32/17</td><td>2/17</td><td>true</td><td>true</td></tr>
<tr><td>1/16</td><td>10</td><td>5/2</td><td>40</td><td>−15/17</td><td>2/17</td><td>32/17</td><td>true</td><td>true</td></tr>
<tr><td>256</td><td>10</td><td>160</td><td>5/8</td><td>255/257</td><td>512/257</td><td>2/257</td><td>true</td><td>true</td></tr>
<tr><td>1/256</td><td>10</td><td>5/8</td><td>160</td><td>−255/257</td><td>2/257</td><td>512/257</td><td>true</td><td>true</td></tr></table>
<p class="small">Alle Zeilen erfüllen f₊·f₋=f₀², beide strikten Abstände sind positiv und daher
sind auch beide nichtstrikten Mitgliedschaftsbedingungen wahr. Der f₀-Slider zeigt die
Skaleninvarianz; u und 1/u liefern β(1/u)=−β(u).</p></div></section>

<section><h2>5. Grenzfälle, Gegenbeispiele und Totalisierung</h2><div class="grid">
<div class="panel"><h3>Grenzfälle und Endpunktsemantik</h3><ul>
<li><code>u→∞</code>: β→1 von unten; <code>u→0⁺</code>: β→−1 von oben. Für jedes endliche
positive u bleibt die stärkere Ioo-Aussage wahr; die Endpunkte werden nicht erreicht.</li>
<li>Die manuellen Buttons β=−1 und β=+1 zeigen dagegen nur die Mengendifferenz:
<code>Ioo=false</code>, <code>Icc=true</code>. Sie sind keine <code>ofRatio</code>-Presets und
kein Nachweis endlicher Erreichbarkeit.</li>
<li>Das Zieltheorem ist schwächer als <code>betaRec_mem_Ioo</code>; es darf nicht als Beweis
für <code>β=−1</code> oder <code>β=1</code> gelesen werden.</li></ul></div>
<div class="panel"><h3>Gegenbeispiele und degenerierte Division</h3><ul>
<li>f₊=2, f₋=−1 ergibt β=3: <code>Ioo=false</code> und <code>Icc=false</code>. Das Tripel
ist keine RecipDoppler-Instanz.</li>
<li>f₊=−1, f₋=2 ergibt β=−3: ebenfalls außerhalb beider Intervalle und keine zulässige Struktur.</li>
<li>f₊=1, f₋=−1 ergibt Nenner 0. Leans totalisierte Division liefert β=2/0=0 und damit
degenerativ wahre Mitgliedschaften. Das ist <strong>kein</strong> Beweis allgemeiner
Hypothesenunabhängigkeit.</li></ul></div></div>
<p class="small"><strong>Formale Negativkontrollen:</strong> 22 benannte Lean-Theoreme prüfen
Icc/Ioo-Endpunkte, Außenwerte, unabhängige <code>ofRatio</code>-Beispiele, die Reziprok-Symmetrie,
ungültige Strukturen und Totaldivision: <a href="../@@EV@@/negative-controls/NegativeControls.lean">NegativeControls.lean</a>,
<a href="../@@EV@@/negative-controls/run1/compile.log">Compile- und Axiomlog</a> und
<a href="../@@EV@@/negative-controls/run1/reproduction.json">Report</a>. Zwei Läufe sind
byte-identisch, 22/22 Axiomzeilen ohne <code>sorryAx</code>, Exit 0/0/0; Report-SHA-256
<code>@@CONTROLS_SHA@@</code>. Kein Kontrolleteil verwendet <code>betaRec_mem_Icc</code> oder
<code>betaRec_mem_Ioo</code> als Beweiszutat.</p></section>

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
Das Zieltheorem steht in Zeilen 76–77; <code>betaRec_mem_Ioo</code> in Zeilen 73–74 und
<code>betaRec</code> in Zeile 47.</p>
<details><summary>Gesamte Quelle anzeigen</summary><pre>@@SOURCE_HTML@@</pre></details></div></section>

<section><h2>8. Wissenschaftliche Bedeutung, Gültigkeitsgrenzen und Historie</h2><div class="panel">
<p>Die geschlossene Intervallmitgliedschaft ist die mengentheoretisch schwächere Folgerung aus
der bereits bewiesenen offenen Mitgliedschaft. Sie wird im Quellmodul später für
<code>Real.artanh_eq_half_log</code> verwendet; der dortige <code>artanh_betaRec</code>-Beweis
ist eine separate Deklaration und wird durch diese Seite <strong>nicht</strong> mitverifiziert.</p>
<p><strong>Gültigkeitsgrenzen:</strong> Aus der Inklusion folgt keine endliche Erreichbarkeit der
Endpunkte, keine physikalische Uhrenselektion, Messanordnung oder empirische Bestätigung.
Die RecipDoppler-Struktur bleibt Voraussetzung. Totalisierte Division darf nicht als
Hypothesenunabhängigkeit interpretiert werden.</p>
<p><strong>Historie:</strong> Zeilen 76–77 sind in <code>e033990af3ba34e1dca1d2f21a4570ee6141f190</code>,
<code>2dc7467bae070633b8525f39697ec8c4ab312c8d</code> und HEAD
<code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code> byte-identisch (110 Bytes,
Block-SHA-256 <code>@@BLOCK_SHA@@</code>), direkt per <code>git show</code> verglichen:
<a href="../@@EV@@/history-verification.json">history-verification.json</a>. Snapshots liegen unter
<a href="../@@EV@@/history/README.md">history/</a>; Git-Herkunft bleibt Coordinator-Evidenz.
Receipt-SHA-256 <code>@@RECEIPT_SHA@@</code>, Historien-SHA-256 <code>@@HISTORY_SHA@@</code>.
Keine allgemeine Versionsunabhängigkeit darüber hinaus; dies ist die erste individuelle
Kuration dieser Deklaration.</p></div></section>

<section><h2>9. English version</h2><div class="panel">
<h3>Statement and derivation</h3><p>For every <code>RecipDoppler R</code>, the reconstructed
parameter <code>β=(fPlus−fMinus)/(fPlus+fMinus)</code> belongs to the <strong>closed</strong>
interval <code>Set.Icc (-1) 1</code>. The proof applies
<code>Set.Ioo_subset_Icc_self</code> exactly once to the separately proved open membership
<code>betaRec_mem_Ioo R</code>. It does not reprove the two bounds and does not claim that β
reaches either endpoint.</p>
<h3>Interactive distinction and exact examples</h3><p>With u=fPlus/fMinus&gt;0,
<code>β=(u−1)/(u+1)</code>. The upper trace shows open Ioo with unfilled endpoint markers;
the lower trace shows closed Icc with filled markers. At u=4, β=3/5, β+1=8/5 and 1−β=2/5;
at u=1/4, β=−3/5. Further exact presets cover u=1,2,16,1/16,256,1/256. Manual endpoint
buttons demonstrate Ioo=false and Icc=true at β=±1 without claiming finite-u reachability.</p>
<h3>Counterexamples and formal scope</h3><p>β=3 and β=−3 lie outside both intervals and arise
only outside the structure. Lean's totalized division can produce degenerate membership at a
zero denominator; this is not hypothesis independence. The record has 13 typeDeps and 11
proofDeps and exactly <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>.
Evidence comprises a fresh warning-as-error compile, trustLevel-0 export, target-first 41/41
axiom probe without <code>sorryAx</code>, two byte-identical reproduction runs and 22 independent
Lean negative controls in two byte-identical runs. No physical clock selection, measurement
validation, independent Nanoda replay, external third-party review, or whole-repository build
is claimed.</p></div></section>
</main><script>
(function(){
var logu=document.getElementById('logu'),f0el=document.getElementById('f0'),manual=null;
var presets={'0':0,'1':1,'2':2,'-2':-2,'4':4,'-4':-4,'8':8,'-8':-8};
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){var t=a%b;a=b;b=t;}return a||1;}
function frac(n,d){var g=gcd(n,d);n/=g;d/=g;if(d<0){n=-n;d=-d;}return d===1?String(n):n+'/'+d;}
function exactValues(n){
  if(!Number.isInteger(n)||Math.abs(n)>8)return null;
  var p=n>=0?Math.pow(2,n):1,q=n>=0?1:Math.pow(2,-n),s=p+q;
  return {beta:frac(p-q,s),lower:frac(2*p,s),upper:frac(2*q,s)};
}
function X(b){return 70+(b+1)/2*440;}
function draw(b){
  var raw=X(b),x=Math.max(20,Math.min(540,raw));
  ['ioo-beta-point','icc-beta-point'].forEach(function(id){document.getElementById(id).setAttribute('cx',x);});
  ['ioo-beta-label','icc-beta-label'].forEach(function(id){document.getElementById(id).setAttribute('x',Number(x)+12);});
  var insideIoo=b>-1&&b<1,insideIcc=b>=-1&&b<=1;
  document.getElementById('membership-label').textContent='Ioo: '+insideIoo+' · Icc: '+insideIcc+' · Ioo⊆Icc: '+((!insideIoo)||insideIcc);
  return [insideIoo,insideIcc];
}
function update(){
  var lines=[],membership;
  if(manual){
    var b=manual.beta;membership=draw(b);
    lines.push(manual.label,'β='+b.toFixed(9),'Ioo (−1,1): '+membership[0],'Icc [−1,1]: '+membership[1]);
    if(manual.kind==='endpoint')lines.push('Ioo=false und Icc=true zeigen nur die Endpunktsemantik','endliches positives u erzeugt diesen Endpunkt: false');
    if(manual.kind==='counterexample')lines.push('außerhalb beider Intervalle: '+(membership[0]===false&&membership[1]===false),'keine RecipDoppler-Instanz: true');
    if(manual.kind==='zero')lines.push('Lean totalisiert 2/0=0','degenerativ Ioo=true und Icc=true, aber keine RecipDoppler-Instanz','allgemeine Hypothesenunabhängigkeit bewiesen: false');
  }else{
    var u=Math.pow(2,Number(logu.value)),f0=Number(f0el.value),sq=Math.sqrt(u);
    var fPlus=f0*sq,fMinus=f0/sq,sum=fPlus+fMinus,betaFreq=(fPlus-fMinus)/sum,betaU=(u-1)/(u+1);
    membership=draw(betaFreq);
    lines=['u=f₊/f₋='+u.toFixed(6)+',  f₀='+f0.toFixed(2)+' Hz',
      'f₊='+fPlus.toFixed(9)+',  f₋='+fMinus.toFixed(9)+',  S='+sum.toFixed(9),
      'β(Frequenzen)=(f₊−f₋)/S='+betaFreq.toFixed(9)+',  β(u)=(u−1)/(u+1)='+betaU.toFixed(9),
      'Differenz='+(betaFreq-betaU).toExponential(3),
      'β+1='+(betaFreq+1).toFixed(9)+' > 0: '+(betaFreq+1>0)+',  1−β='+(1-betaFreq).toFixed(9)+' > 0: '+(1-betaFreq>0),
      'Ioo (−1,1): '+membership[0]+',  Icc [−1,1]: '+membership[1]+',  Ioo⊆Icc angewendet: true',
      'endlicher Preset erreicht Endpunkt: '+(betaFreq===-1||betaFreq===1)];
    var exact=exactValues(Number(logu.value));
    if(exact)lines.push('exakt: β='+exact.beta+', β+1='+exact.lower+', 1−β='+exact.upper+', Ioo=true, Icc=true');
  }
  document.getElementById('calc').textContent=lines.join(String.fromCharCode(10));
}
document.querySelectorAll('[data-preset]').forEach(function(b){b.onclick=function(){manual=null;logu.value=String(presets[b.getAttribute('data-preset')]);f0el.value='10';update();};});
document.querySelectorAll('[data-endpoint]').forEach(function(b){b.onclick=function(){manual={kind:'endpoint',beta:Number(b.getAttribute('data-endpoint')),label:'Manueller Endpunkt-Test (kein ofRatio-Preset)'};update();};});
document.querySelectorAll('[data-counterexample]').forEach(function(b){b.onclick=function(){
  var kind=b.getAttribute('data-counterexample');
  if(kind==='upper')manual={kind:'counterexample',beta:3,label:'Gegenbeispiel f₊=2, f₋=−1'};
  if(kind==='lower')manual={kind:'counterexample',beta:-3,label:'Gegenbeispiel f₊=−1, f₋=2'};
  if(kind==='zero')manual={kind:'zero',beta:0,label:'Degeneration f₊=1, f₋=−1 (Nenner 0)'};
  update();};});
logu.oninput=function(){manual=null;update();};f0el.oninput=function(){manual=null;update();};
document.querySelector('.proof-player').addEventListener('proofstep',function(e){document.getElementById('step-formula').textContent=e.detail.step.getAttribute('data-formula');});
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
