#!/usr/bin/env python3
"""Build the individual proof page for betarec_mem_ioo-04263ec48b.

Injects the byte-exact Lean source and genuine trustLevel-0 kernel record into
an authored open-interval proof page. Fails closed on every pinned mismatch.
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
PIN = ROOT / "data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_mem_ioo.jsonl"
OUT = ROOT / "proofs/ssz-v26-freq-betarec-mem-ioo.html"
EV = "data/proof-atlas/evidence/v26_freq_betarec_mem_ioo_b64ceaa0_0bf3722"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    source_path = REPO / SOURCE_REL
    dep_path = REPO / DEP_REL
    assert sha(source_path) == SOURCE_SHA, "target source hash mismatch"
    assert sha(dep_path) == DEP_SHA, "dependency source hash mismatch"
    source = source_path.read_text(encoding="utf-8")
    source_lines = source.splitlines()
    assert source_lines[72:74] == [
        "theorem betaRec_mem_Ioo : betaRec R ∈ Set.Ioo (-1 : ℝ) 1 :=",
        "  ⟨neg_one_lt_betaRec R, betaRec_lt_one R⟩",
    ], "target lines 73-74 mismatch"
    records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines()
               if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == "SSZ.V26.Freq.betaRec_mem_Ioo"
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert len(rec["typeDeps"]) == 13 and len(rec["proofDeps"]) == 14
    required = {
        "SSZ.V26.Freq.betaRec",
        "SSZ.V26.Freq.neg_one_lt_betaRec",
        "SSZ.V26.Freq.betaRec_lt_one",
        "And.intro",
    }
    assert required <= set(rec["proofDeps"]), "component proofDeps missing"
    not_direct = {
        "SSZ.V26.Freq.RecipDoppler.hfPlus",
        "SSZ.V26.Freq.RecipDoppler.hfMinus",
        "SSZ.V26.Freq.RecipDoppler.hf0",
        "SSZ.V26.Freq.RecipDoppler.hprod",
        "SSZ.V26.Freq.fSum_pos",
    }
    assert not not_direct & set(rec["proofDeps"]), "unexpected direct target proofDep"
    receipt_path = ROOT / EV / "receipt.json"
    history_path = ROOT / EV / "history-verification.json"
    assert sha(receipt_path) == "cf4d01840bf5aa1740f9be42a6f74480f6dfd1565edc42d8ad76c47816a8a8fb"
    assert sha(history_path) == "dc5676b5437d5f70012252878d25c2c1b902c1ba2107dafc6e0f657c3779c244"
    history = json.loads(history_path.read_text(encoding="utf-8"))
    assert history["allByteIdentical"] is True

    # Independent exact-arithmetic checks for every authored table row.
    def beta(u: Fraction) -> Fraction:
        return (u - 1) / (u + 1)

    expected = {
        Fraction(4): Fraction(3, 5),
        Fraction(2): Fraction(1, 3),
        Fraction(1): Fraction(0),
        Fraction(1, 2): Fraction(-1, 3),
        Fraction(1, 4): Fraction(-3, 5),
    }
    for u, want in expected.items():
        assert beta(u) == want, (u, beta(u), want)
        assert beta(u) + 1 > 0 and 1 - beta(u) > 0
    assert beta(Fraction(4)) + 1 == Fraction(8, 5)
    assert 1 - beta(Fraction(4)) == Fraction(2, 5)
    assert beta(Fraction(1, 4)) + 1 == Fraction(2, 5)
    assert 1 - beta(Fraction(1, 4)) == Fraction(8, 5)

    type_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(d)}</code></li>" for d in rec["proofDeps"])
    elaborated = html.escape(rec["elaboratedType"])
    source_html = html.escape(source)
    github = f"https://github.com/error-wtf/beweise/blob/{COMMIT}/{SOURCE_REL}"

    page = rf"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico">
<title>betaRec_mem_Ioo – interaktiver Beweis für −1 &lt; β &lt; 1</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html">Proof Atlas</a> · <a href="../index.html">Portal-Übersicht</a> · <a href="ssz-v26-freq-betarec-sq-add-drec-sq.html">β²+D²=1</a> · <a href="ssz-v26-freq-drec-eq-inv-gammarec.html">D=1/γ</a></nav>
<header id="theorem-detail"><span class="badge">KERNEL_AUDITED · UNBEDINGT IM FORMALEN KONTEXT</span>
<h1><code>SSZ.V26.Freq.betaRec_mem_Ioo</code></h1>
<p class="muted">Eigene Beweisseite · beweise@<code>0bf3722</code> · DynamicReciprocalFrequencyReconstruction.lean:73–74<br>
Quell-SHA-256: <code>{SOURCE_SHA}</code></p>
<p><a href="{github}#L73-L74">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_mem_ioo.jsonl">Kernel-Export (Pin)</a> · <a href="../{EV}/receipt.json">Prüf-Receipt</a> · <a href="../{EV}/run1/reproduction.json">Reproduktion Lauf 1</a> · <a href="../{EV}/run2/reproduction.json">Lauf 2</a> · <a href="../{EV}/history-verification.json">Historienvergleich</a></p></header>

<section class="panel"><h2>1. Exakte Aussage, Voraussetzungen und Definitionen</h2>
<pre>theorem betaRec_mem_Ioo : betaRec R ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨neg_one_lt_betaRec R, betaRec_lt_one R⟩</pre>
<p class="formula">Behauptung: −1 &lt; β &lt; 1 &nbsp; mit &nbsp; β = (f₊−f₋)/(f₊+f₋).</p>
<p><code>Set.Ioo a b</code> ist das <strong>offene</strong> Intervall: Mitgliedschaft bedeutet
ein Paar aus <code>a &lt; x</code> und <code>x &lt; b</code>. Die Struktur
<code>RecipDoppler</code> (Zeilen 35–42) liefert <code>0 &lt; fPlus</code>,
<code>0 &lt; fMinus</code>, <code>0 &lt; f0</code> und <code>fPlus * fMinus = f0 ^ 2</code>.
Verwendet werden <code>betaRec</code> (Zeile 47) und <code>fSum_pos</code> (Zeile 58:
<code>0 &lt; f₊+f₋</code>). Die Produktidentität bleibt eine Strukturhypothese; für die
beiden Schranken selbst wird sie nicht benötigt.</p>
<h3>Die beiden tatsächlich angewendeten Komponententheoreme</h3>
<pre>theorem betaRec_lt_one : betaRec R &lt; 1 := by
  unfold betaRec
  exact (div_lt_one (fSum_pos R)).mpr (by linarith [R.hfMinus])

theorem neg_one_lt_betaRec : -1 &lt; betaRec R := by
  unfold betaRec
  rw [lt_div_iff₀ (fSum_pos R)]
  linarith [R.hfPlus]</pre>
<p><strong>Abhängigkeits-Abgrenzung (maschinell über den Pin geprüft):</strong> Der Zielrecord
enthält <code>betaRec</code>, <code>neg_one_lt_betaRec</code>, <code>betaRec_lt_one</code>
und <code>And.intro</code> in seinen 14 proofDeps. <code>hfPlus</code>, <code>hfMinus</code>,
<code>hf0</code>, <code>hprod</code> und <code>fSum_pos</code> sind <strong>keine direkten</strong>
proofDeps dieses Zielrecords; die Positivität und Nennerpositivität stecken in den beiden
Komponententheoremen. Das ist keine Behauptung, dass diese Voraussetzungen unwichtig wären.</p>
<h3>Elaborierter Typ (Kernel-Export, trustLevel 0)</h3>
<pre>{elaborated}</pre>
<table><tr><th>Prüfung</th><th>Evidenz</th></tr>
<tr><td>Frischer Compile</td><td>Zielmodul + direkte Importabhängigkeit, <code>-DwarningAsError=true</code>, Exit 0, <a href="../{EV}/run1/compile.log">compile.log</a> (endet <code>ENDE 0</code>)</td></tr>
<tr><td>Kernel/Typ</td><td>Elaborierter Typ, 13 typeDeps/14 proofDeps und Axiome im <a href="../data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_mem_ioo.jsonl">Pin-Record</a>; Erzeugung mit trustLevel 0</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; Ziel-voran-Probe 41/41 ohne <code>sorryAx</code>: <a href="../{EV}/run1/axiom-probe.log">axiom-probe.log</a></td></tr>
<tr><td>Reproduktion</td><td>Zwei unabhängige Invocationen von <a href="../scripts/reproduce_v26_freq_betarec_mem_ioo_unit.py">reproduce_v26_freq_betarec_mem_ioo_unit.py</a>: sechs Textartefakte einschließlich AxiomProbe.lean byte-identisch, beide Olean-Hashes identisch, Zielrecord deep-JSON-gleich mit dem Pin</td></tr>
<tr><td>Mathematischer Review</td><td><span class="ok">Herleitung unabhängig geprüft</span>; <a href="../data/proof-atlas/review/v26-freq-betarec-mem-ioo.md">Review mit Schema-2-Integritätsaudit</a> und <a href="../data/proof-atlas/review/v26-freq-betarec-mem-ioo-principles.csv">achtzeiligem Goldset</a></td></tr></table></section>

<section id="visualization"><h2>2. Interaktive Veranschaulichung: das offene Intervall (−1, 1)</h2><div class="panel">
<p>Mit <span class="formula">u = f₊/f₋ &gt; 0</span> folgt durch Kürzen des positiven Faktors f₋:
<span class="formula">β = (u−1)/(u+1)</span>. Die Seite rechnet β zusätzlich direkt aus
den Frequenzen und zeigt die Differenz beider Wege. Die Endpunkte −1 und +1 sind als
<strong>offene Kreise</strong> gezeichnet; der aktuelle Punkt liegt nur dann im Intervall,
wenn beide live berechneten Abstände <span class="formula">β+1 &gt; 0</span> und
<span class="formula">1−β &gt; 0</span> echt positiv sind.</p>
<div class="controls">
<label>log₂(u) <input id="logu" type="range" min="-4" max="4" step="0.05" value="2"></label>
<label>f₀ <input id="f0" type="range" min="1" max="20" step="0.5" value="10"> Hz</label>
</div>
<div class="controls">
<button data-preset="0">u=1</button><button data-preset="1">u=2</button><button data-preset="2">u=4</button>
<button data-preset="-1">u=1/2</button><button data-preset="-2">u=1/4</button>
<span class="small muted">β hängt mathematisch nur von u ab, nicht von f₀.</span>
</div>
<svg viewBox="0 0 560 230" role="img" aria-label="Offenes Intervall von minus 1 bis 1 mit aktuellem beta-Punkt">
<line x1="70" y1="120" x2="510" y2="120" stroke="#8ea4c7" stroke-width="2"/>
<line id="interval-line" x1="70" y1="120" x2="510" y2="120" stroke="#7ee2a8" stroke-width="8" stroke-linecap="round"/>
<line x1="290" y1="106" x2="290" y2="134" stroke="#8ea4c7"/>
<text x="58" y="154" class="label">−1</text><text x="282" y="154" class="label">0</text><text x="500" y="154" class="label">+1</text>
<circle id="lower-bound" cx="70" cy="120" r="10" fill="#111827" stroke="#ffcc66" stroke-width="3"/>
<circle id="upper-bound" cx="510" cy="120" r="10" fill="#111827" stroke="#ffcc66" stroke-width="3"/>
<circle id="beta-point" cx="290" cy="120" r="10" fill="#ff7b72"/>
<text id="point-label" x="300" y="92" class="label">β</text>
<text x="70" y="42" class="label">offene Grenzen: nicht erreicht</text>
</svg>
<pre id="calc" class="viz-output"></pre>
<p class="small">Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: Set.Ioo verlangt ein Paar aus zwei strikten Ungleichungen</span></p>
</div></section>

<section id="proof-player" class="proof-player"><h2>3. Herleitung mit Proof Player (3 Schritte)</h2><div class="panel">
<p class="small muted"><strong>Ehrlichkeitsvermerk:</strong> Das Zieltheorem ist ein kurzer
Term, keine Taktikfolge: <code>⟨neg_one_lt_betaRec R, betaRec_lt_one R⟩</code>. Der Player
zerlegt didaktisch die Intervallmitgliedschaft in das Paar und zeigt danach die beiden
tatsächlich zitierten Komponententheoreme. Er erfindet keine zusätzlichen formalen Schritte.</p>
<div class="controls"><button id="prev">◀ Zurück</button><button id="next">Weiter ▶</button><button id="play">Automatisch ▶</button><button id="reset">↺ Neustart</button><button id="fullscreen">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="2" value="0" style="width:100%" aria-label="Beweisschritt">
<article class="step" data-formula="Schritt 1: β ∈ Set.Ioo (−1) 1 bedeutet −1 &lt; β ∧ β &lt; 1"><h3>1. Offene Intervallmitgliedschaft als Paar</h3>
<p class="formula">Zielzerlegung: (−1 &lt; β, β &lt; 1)</p>
<p>Die spitzen Klammern <code>⟨... , ...⟩</code> liefern genau die beiden Komponenten, die
<code>Set.Ioo</code> verlangt. In der Visualisierung bleiben die Endpunkte deshalb offen;
ein Punkt auf −1 oder +1 würde nicht genügen.</p>
<pre>theorem betaRec_mem_Ioo : betaRec R ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨neg_one_lt_betaRec R, betaRec_lt_one R⟩</pre></article>
<article class="step" data-formula="Schritt 2: untere Schranke −1 &lt; β aus 0 &lt; f₊"><h3>2. Untere Schranke mit <code>neg_one_lt_betaRec</code></h3>
<p class="formula">−(f₊+f₋) &lt; f₊−f₋ &nbsp; ⇔ &nbsp; 0 &lt; 2f₊</p>
<p>Nach <code>unfold betaRec</code> formt <code>lt_div_iff₀ (fSum_pos R)</code> die Ungleichung
mit dem positiven Nenner um. <code>linarith [R.hfPlus]</code> schließt sie aus
<code>0 &lt; f₊</code>. Der live angezeigte Abstand β+1 ist genau die dafür relevante
positive Größe.</p>
<pre>theorem neg_one_lt_betaRec : -1 &lt; betaRec R := by
  unfold betaRec
  rw [lt_div_iff₀ (fSum_pos R)]
  linarith [R.hfPlus]</pre></article>
<article class="step" data-formula="Schritt 3: obere Schranke β &lt; 1 aus 0 &lt; f₋"><h3>3. Obere Schranke mit <code>betaRec_lt_one</code></h3>
<p class="formula">f₊−f₋ &lt; f₊+f₋ &nbsp; ⇔ &nbsp; 0 &lt; 2f₋</p>
<p><code>div_lt_one (fSum_pos R)</code> reduziert β&lt;1 auf
<code>f₊−f₋ &lt; f₊+f₋</code>; <code>linarith [R.hfMinus]</code> beweist dies aus
<code>0 &lt; f₋</code>. Zusammen mit Schritt 2 entsteht genau das vom Zielterm verlange Paar.
Der zweite live angezeigte Abstand 1−β bleibt damit echt positiv.</p>
<pre>theorem betaRec_lt_one : betaRec R &lt; 1 := by
  unfold betaRec
  exact (div_lt_one (fSum_pos R)).mpr (by linarith [R.hfMinus])</pre></article>
</div></section>

<section><h2>4. Berechenbare Beispiele (exakt)</h2><div class="panel">
<table><tr><th>u = f₊/f₋</th><th>f₀</th><th>f₊</th><th>f₋</th><th>β = (u−1)/(u+1)</th><th>β+1</th><th>1−β</th></tr>
<tr><td>4</td><td>10</td><td>20</td><td>5</td><td>3/5</td><td>8/5</td><td>2/5</td></tr>
<tr><td>2</td><td>10</td><td>10√2</td><td>5√2</td><td>1/3</td><td>4/3</td><td>2/3</td></tr>
<tr><td>1</td><td>10</td><td>10</td><td>10</td><td>0</td><td>1</td><td>1</td></tr>
<tr><td>1/2</td><td>10</td><td>5√2</td><td>10√2</td><td>−1/3</td><td>2/3</td><td>4/3</td></tr>
<tr><td>1/4</td><td>10</td><td>5</td><td>20</td><td>−3/5</td><td>2/5</td><td>8/5</td></tr></table>
<p class="small">Alle Zeilen erfüllen f₊·f₋=f₀² und beide strikten Abstände sind positiv.
Die Presets rechnen β zusätzlich aus den Frequenzen nach; bei ganzzahligen log₂(u)-Presets
wird β als exakter Bruch ausgegeben. u und 1/u liefern entgegengesetzte Vorzeichen:
β(1/u) = −β(u).</p></div></section>

<section><h2>5. Grenzfälle, Gegenbeispiele und Degeneration</h2><div class="grid">
<div class="panel"><h3>Grenzfälle im zulässigen Bereich</h3><ul>
<li><code>u=1</code>: f₊=f₋ und β=0; beide Abstände sind 1.</li>
<li><code>u→∞</code>: β→1 von unten; <code>u→0⁺</code>: β→−1 von oben. Für jedes endliche
positive u bleiben beide Ungleichungen strikt. Die offenen Endpunkte werden also nicht erreicht.</li>
<li>Die Symmetrie β(1/u)=−β(u) erklärt die paarweisen Beispiele u=4/1/4 und u=2/1/2.</li></ul></div>
<div class="panel"><h3>Gegenbeispiele bei verletzter Positivität</h3><ul>
<li>f₊=2, f₋=−1: Nenner 1, β=3. Damit ist β&lt;1 falsch. Das Tripel ist keine
<code>RecipDoppler</code>-Instanz (verletzt <code>hfMinus</code> und <code>hprod</code>),
zeigt aber, warum die obere Schranke die Positivität von f₋ braucht.</li>
<li>f₊=−1, f₋=2: Nenner 1, β=−3. Damit ist −1&lt;β falsch; hier verletzt das Tripel
<code>hfPlus</code> und <code>hprod</code>.</li>
<li>f₊=1, f₋=−1: Nenner 0. Leans totalisierte Division liefert β=0 und damit degenerativ
eine wahre Mitgliedschaft, obwohl keine zulässige Struktur vorliegt. Das ist ein
Semantik-Sonderfall, <strong>kein</strong> Beweis allgemeiner Hypothesenunabhängigkeit.</li></ul></div></div></section>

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
SHA-256 <code>{SOURCE_SHA}</code>, Stand Commit <code>0bf3722</code>. Das Zieltheorem steht in Zeilen 73–74,
seine Komponenten in Zeilen 64–71.</p>
<details><summary>Gesamte Quelle anzeigen</summary><pre>{source_html}</pre></details></div></section>

<section><h2>8. Wissenschaftliche Bedeutung, Gültigkeitsgrenzen und Historie</h2><div class="panel">
<p>Die offene Schranke −1&lt;β&lt;1 charakterisiert den zulässigen Parameterbereich der
rekonstruierten Geschwindigkeitsgröße und ist die Definitionsvoraussetzung für spätere
Rapiditätsformeln. Deren gesonderte Beweise werden durch diese Seite <strong>nicht</strong>
mitverifiziert. Zusammen mit den eigenständig kuratierten Identitäten
<a href="ssz-v26-freq-betarec-sq-add-drec-sq.html">β²+D²=1</a> und
<a href="ssz-v26-freq-drec-eq-inv-gammarec.html">D=1/γ</a> wird der algebraische
Parameterzusammenhang sichtbar; daraus folgt keine physikalische Uhrenselektion.</p>
<p><strong>Gültigkeitsgrenzen:</strong> Die Doppler-Produktidentität ist eine Annahme der
Struktur, wird für diese beiden Schranken aber nicht verwendet. Aus dem Theorem folgen keine
Messanordnung und keine empirische Bestätigung. Die Gegenbeispiele in Abschnitt 5 zeigen
konkret das Versagen bei verletzter Positivität; der totalisierte Divisionsfall beweist keine
allgemeine Unabhängigkeit von Voraussetzungen.</p>
<p><strong>Quellenrevision und Historie:</strong> Das Theorem ist in den Fassungen
<code>e033990af3ba34e1dca1d2f21a4570ee6141f190</code>,
<code>2dc7467bae070633b8525f39697ec8c4ab312c8d</code> und am aktuellen HEAD
<code>0bf3722a4e9bb07344f3b615fa00cf148182b36c</code> in Zeilen 73–74
<strong>byte-identisch</strong> (111 Bytes, Block-SHA-256
<code>e9d579b118f58717cfd2c882f6d3ccbbe9003e140518424aa593862050a35d5e</code>), direkt per
<code>git show</code> verglichen: <a href="../{EV}/history-verification.json">history-verification.json</a>.
Eine allgemeine Versionsunabhängigkeit über diese drei Fassungen hinaus wird nicht behauptet;
dieser Datensatz ist die erste individuelle Kuration.</p></div></section>

<section><h2>9. English version</h2><div class="panel">
<h3>Statement and hypotheses</h3>
<p>For every <code>RecipDoppler</code> structure <code>R</code> with positive
<code>fPlus</code>, <code>fMinus</code>, <code>f0</code> and
<code>fPlus·fMinus=f0²</code>, the reconstructed parameter
<code>β=(fPlus−fMinus)/(fPlus+fMinus)</code> belongs to the <strong>open</strong> interval
<code>Set.Ioo (-1) 1</code>, i.e. <strong>−1 &lt; β &lt; 1</strong>. The product identity is
part of the structure but is not needed for these two bounds.</p>
<h3>Derivation</h3>
<ol><li><code>Set.Ioo</code> membership is a pair of strict inequalities.</li>
<li><code>neg_one_lt_betaRec R</code> proves the lower bound: after unfolding and
<code>lt_div_iff₀ (fSum_pos R)</code>, <code>linarith [R.hfPlus]</code> reduces it to
<code>0 &lt; 2·fPlus</code>.</li>
<li><code>betaRec_lt_one R</code> proves the upper bound: <code>div_lt_one (fSum_pos R)</code>
and <code>linarith [R.hfMinus]</code> reduce it to <code>0 &lt; 2·fMinus</code>.
The target term combines exactly these two theorems with <code>And.intro</code>.</li></ol>
<h3>Examples, counterexamples and limits</h3>
<p>With u=fPlus/fMinus&gt;0, β=(u−1)/(u+1). Thus u=4 gives β=3/5, u=1 gives 0,
u=1/4 gives −3/5, and u=2 gives 1/3. As u→∞ or u→0⁺, β approaches +1 or −1 without
reaching either endpoint. If fPlus=2 and fMinus=−1, then β=3, refuting the upper bound
outside the hypotheses; if fPlus=−1 and fMinus=2, then β=−3, refuting the lower bound.
Lean's totalized division can produce degenerate membership when the denominator is zero;
this is not a proof of general hypothesis independence.</p>
<h3>Formal scope</h3>
<p>The target record has 13 typeDeps and 14 proofDeps and exactly the standard axioms
<code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>. Evidence comprises
a fresh warning-as-error compile, trustLevel-0 export, a target-first 41/41 axiom probe without
<code>sorryAx</code>, and two byte-identical reproduction runs with pin equality. No physical
clock selection, measurement validation, independent Nanoda replay, external third-party review,
or whole-repository build is claimed.</p></div></section>
</main><script>
(function(){{
var logu=document.getElementById('logu'),f0el=document.getElementById('f0');
var presets={{'0':0,'1':1,'2':2,'-1':-1,'-2':-2}};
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
  var lower=betaFreq+1,upper=1-betaFreq;
  var x=X(betaFreq),p=document.getElementById('beta-point');
  p.setAttribute('cx',x);
  document.getElementById('point-label').setAttribute('x',Number(x)+12);
  var lines=['u=f₊/f₋='+u.toFixed(6)+',  f₀='+f0.toFixed(2)+' Hz',
    'f₊='+fPlus.toFixed(9)+',  f₋='+fMinus.toFixed(9),
    'β(Frequenzen)=(f₊−f₋)/(f₊+f₋)='+betaFreq.toFixed(9),
    'β(u)=(u−1)/(u+1)='+betaU.toFixed(9)+',  Differenz='+delta.toExponential(3),
    'β+1='+lower.toFixed(9)+' > 0: '+(lower>0),
    '1−β='+upper.toFixed(9)+' > 0: '+(upper>0),
    'offene Mitgliedschaft −1<β<1: '+(lower>0&&upper>0)];
  var exact=exactBeta(Number(logu.value));
  if(exact){{
    var bn=exact.n,bd=exact.d;
    lines.push('exakt: β='+frac(bn,bd)+', β+1='+frac(bn+bd,bd)+', 1−β='+frac(bd-bn,bd));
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
