#!/usr/bin/env python3
"""Build the individual weighted_split research page from frozen evidence.

Two official Lean runs and two revision-2 control runs are verified fail-closed.
Exact rational fixtures test the implementation; they are not a substitute for
the proof and no numerical sample is presented as a general verification.
"""
from __future__ import annotations

import hashlib
import html
import json
import os
from fractions import Fraction
from pathlib import Path

from portal_shell import migrate_html

ROOT = Path(__file__).resolve().parent.parent
REPO = Path(os.environ.get("BEWEISE_REPO", str(ROOT.parent / "beweise-repo")))
SOURCE_REL = "eigen/riemann/lean-bridge/EnergyReduction.lean"
SOURCE_SHA = "eda102a09c30872785cfb20bf5484b6c8aee7e8f573d0276a31a4f62057a9333"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
ID = "weighted_split-59b5a4963b"
PIN_REL = "data/proof-atlas/kernel-exports/weighted_split.jsonl"
PIN_SHA = "2a00d65cb3c2d9090e53eeafec8ad67c4e77aa76a964bafc5f0efd2c35466f81"
EV_REL = "data/proof-atlas/evidence/weighted_split_59b5a4963b_0bf3722"
EVIDENCE_SHA = "7578105540ffc81dd79be0a5cdacaa200ef971ce5325dde81f4619e08676e23c"
HISTORY_SHA = "461b9dff523ca41261991c6608e5b728ea51b41b3e18599c99f95105887c5961"
RUN_SHA = "c6f9a402a556996243a276e962c4af298e5319a148dc0091677e7a94cb238478"
CONTROL_SHA = "3ab976cd71340efbef34146187d473eff49b78327052c4d33f0c5e8ecebe4331"
BLOCK_SHA = "bc38d49f6a7062789d1951bd2136e02465aff973d4b1fb6764e634c9f5cd11bc"
OLEAN_SHA = "28e23428465b9cb83eec6838008745a370a9e4bd7d9e10001058d6eae4a55ec2"
OUT = ROOT / "proofs/rh-weighted-split.html"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def frac(value: str | int) -> Fraction:
    return Fraction(value)


def calculate(s: Fraction, wp: Fraction, w: Fraction) -> dict[str, Fraction]:
    a = s * wp ** 2
    b = 2 * w ** 2
    return {"a": a, "b": b, "sum": a + b, "altered": a - b,
            "hS": s >= 0, "hcoef": a + b == 0,
            "conclusion": a == 0 and b == 0}


def exact(value: Fraction) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def main() -> int:
    source_path = REPO / SOURCE_REL
    source_bytes = source_path.read_bytes()
    source = source_bytes.decode("utf-8")
    assert sha(source_path) == SOURCE_SHA and len(source_bytes) == 1816
    theorem_bytes = b"".join(source_bytes.splitlines(keepends=True)[33:38])
    assert len(theorem_bytes) == 271
    assert hashlib.sha256(theorem_bytes).hexdigest() == BLOCK_SHA
    theorem_source = theorem_bytes.decode("utf-8")
    assert theorem_source.startswith("theorem weighted_split {SΦ w' w : ℝ}")
    assert all(token in theorem_source for token in ("have h1", "have h2", "positivity", "refine", "linarith"))

    pin_path = ROOT / PIN_REL
    assert sha(pin_path) == PIN_SHA
    pin_lines = pin_path.read_text(encoding="utf-8").splitlines()
    assert pin_lines[0] == "KERNEL_EXPORT_BEGIN" and pin_lines[-1] == "KERNEL_EXPORT_END 1"
    records = [json.loads(line) for line in pin_lines if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == "weighted_split" and rec["module"] == "EnergyReduction"
    assert rec["kind"] == "theorem" and not rec["isPrivate"] and not rec["isInternal"]
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert len(rec["typeDeps"]) == 25 and len(rec["proofDeps"]) == 150
    for dep in ("mul_nonneg", "Even.pow_nonneg", "And.intro",
                "Mathlib.Tactic.Linarith.eq_of_not_lt_of_not_gt", "sub_eq_zero_of_eq"):
        assert dep in rec["proofDeps"]
    for dep in ("weighted_split", "energy_reduction", "RiemannHypothesis", "Real.exp", "Real.log", "deriv"):
        assert dep not in rec["proofDeps"]
    assert "sorryAx" not in rec["axioms"]

    ev = ROOT / EV_REL
    assert sha(ev / "source-record.json") == EVIDENCE_SHA
    assert sha(ev / "history-verification.json") == HISTORY_SHA
    evidence = json.loads((ev / "source-record.json").read_text(encoding="utf-8"))
    history = json.loads((ev / "history-verification.json").read_text(encoding="utf-8"))
    inputs = json.loads((ev / "reproduction-inputs.json").read_text(encoding="utf-8"))
    assert inputs["officialStatus"] == "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2"
    assert rec["elaboratedType"] == inputs["acceptance"]["elaboratedTypeExact"]
    assert evidence["recordsDeepEqual"] is True
    assert evidence["evidenceStatus"] == "FRESH_TWO_OFFICIAL_LEAN_COMPILES_KERNEL_EXPORT_AND_AXIOM_PROBES_PLUS_TWO_CONTROL_RUNS"
    assert evidence["theoremBlockSha256"] == BLOCK_SHA and evidence["theoremBlockBytes"] == 271
    assert evidence["targetOleanSha256BothRuns"] == OLEAN_SHA
    assert len(evidence["failedAttempts"]) == 3
    assert evidence["negativeControls"]["controlRevision"] == 2
    assert len(evidence["runs"]) == 2 and len(evidence["negativeControls"]["runs"]) == 2
    assert evidence["consumerScan"]["formalConsumerOrImportFound"] is False
    for run in ("run1", "run2"):
        report_path = ev / run / "reproduction.json"
        assert sha(report_path) == RUN_SHA
        report = json.loads(report_path.read_text(encoding="utf-8"))
        assert report["ok"] and report["recordEqualsPin"] and report["noSorryAx"]
        assert report["targetRecord"] == rec
        assert report["exitCodes"] == {"compile": 0, "kernelExport": 0, "axiomProbe": 0}
        control_path = ev / "negative-controls" / run / "reproduction.json"
        assert sha(control_path) == CONTROL_SHA
        control = json.loads(control_path.read_text(encoding="utf-8"))
        assert control["ok"] and control["contamination"]["whitelistRejected"]
        assert control["sorryControl"]["strictCompileRejected"]
        assert control["brokenTarget"]["strictCompileRejected"]
        assert control["counterexamples"] == ["control_hS_necessary", "control_hcoef_necessary", "control_coefficient_two_necessary"]
    for name in ("AxiomProbe.lean", "compile.log", "kernel-export.raw.log", "axiom-probe.log", "target.jsonl", "reproduction.json"):
        assert (ev / "run1" / name).read_bytes() == (ev / "run2" / name).read_bytes()
    control_files = sorted(path.name for path in (ev / "negative-controls" / "run1").iterdir() if path.is_file())
    for name in control_files:
        assert (ev / "negative-controls" / "run1" / name).read_bytes() == (ev / "negative-controls" / "run2" / name).read_bytes()
    assert history["theoremBlockSha256"] == BLOCK_SHA and len(history["results"]) == 3
    for result in history["results"]:
        snapshot = ROOT / result["snapshot"]["path"]
        data = snapshot.read_bytes()
        assert sha(snapshot) == result["snapshot"]["sha256"] == SOURCE_SHA
        assert b"".join(data.splitlines(keepends=True)[33:38]) == theorem_bytes

    fixtures = {
        "Gültig: SΦ=0, w′ beliebig": (frac(0), frac(3), frac(0)),
        "Gültig: SΦ>0": (frac(2), frac(0), frac(0)),
        "Gültig rational": (frac("1/2"), frac(0), frac(0)),
        "hS verletzt (Gegenbeispiel ohne hS)": (frac(-2), frac(1), frac(1)),
        "hcoef verletzt": (frac(1), frac(1), frac(0)),
        "Veränderte Hypothese A−B=0": (frac(2), frac(1), frac(1)),
    }
    calculated = {name: calculate(*args) for name, args in fixtures.items()}
    for name in ("Gültig: SΦ=0, w′ beliebig", "Gültig: SΦ>0", "Gültig rational"):
        assert calculated[name]["hS"] and calculated[name]["hcoef"] and calculated[name]["conclusion"]
    assert calculated["hS verletzt (Gegenbeispiel ohne hS)"]["sum"] == 0
    assert calculated["hS verletzt (Gegenbeispiel ohne hS)"]["a"] == -2
    assert calculated["hS verletzt (Gegenbeispiel ohne hS)"]["b"] == 2
    assert calculated["hcoef verletzt"]["sum"] == 1
    assert calculated["Veränderte Hypothese A−B=0"]["altered"] == 0
    assert not calculated["Veränderte Hypothese A−B=0"]["conclusion"]

    rows = []
    for name, args in fixtures.items():
        got = calculated[name]
        applicable = got["hS"] and got["hcoef"]
        rows.append(
            "<tr><td>" + html.escape(name) + "</td><td>" + "</td><td>".join(exact(x) for x in args) +
            "</td><td>" + exact(got["a"]) + "</td><td>" + exact(got["b"]) +
            "</td><td>" + exact(got["sum"]) + "</td><td>" + exact(got["altered"]) +
            "</td><td>" + str(applicable).lower() + "</td><td>" + str(got["conclusion"]).lower() + "</td></tr>"
        )
    examples_html = "".join(rows)
    type_deps = "".join(f"<li><code>{html.escape(dep)}</code></li>" for dep in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(dep)}</code></li>" for dep in rec["proofDeps"])

    replacements = {
        "@@ID@@": ID, "@@SOURCE_SHA@@": SOURCE_SHA, "@@SOURCE_REL@@": SOURCE_REL,
        "@@COMMIT@@": COMMIT, "@@EV@@": EV_REL, "@@PIN_SHA@@": PIN_SHA,
        "@@BLOCK_SHA@@": BLOCK_SHA, "@@ELABORATED@@": html.escape(rec["elaboratedType"]),
        "@@TYPE_DEPS@@": type_deps, "@@PROOF_DEPS@@": proof_deps,
        "@@SOURCE_BYTES@@": str(len(source_bytes)), "@@SOURCE_HTML@@": html.escape(source),
        "@@THEOREM_HTML@@": html.escape(theorem_source),
        "@@LEAN_VERSION@@": html.escape(evidence["leanVersion"]),
        "@@MATHLIB@@": evidence["mathlibRevision"], "@@EXAMPLES@@": examples_html,
        "@@EVIDENCE_SHA@@": EVIDENCE_SHA, "@@HISTORY_SHA@@": HISTORY_SHA,
        "@@RUN_SHA@@": RUN_SHA, "@@CONTROL_SHA@@": CONTROL_SHA, "@@OLEAN_SHA@@": OLEAN_SHA,
        "@@FIXED_INPUTS_SHA@@": sha(ev / "reproduction-inputs.json"),
        "@@CONTROL_INPUTS_SHA@@": sha(ev / "negative-controls" / "reproduction-inputs.json"),
    }
    page = r"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico"><title>weighted_split – Summe zweier nichtnegativer Terme gleich null</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<header id="theorem-detail"><span class="badge">ZWEI FRISCHE OFFIZIELE LEAN-LÄUFE · NUR DIESE DEKLARATION</span>
<h1><code>weighted_split</code></h1>
<p class="muted">Individuelle deutsche und englische Forschungsseite · beweise@<code>0bf3722</code> · <code>eigen/riemann/lean-bridge/EnergyReduction.lean:34–38</code><br>
Quell-SHA-256: <code>@@SOURCE_SHA@@</code> · Deklarations-ID: <code>@@ID@@</code><br>
Permanente Ziel-URL: <code>https://error-wtf.github.io/ssz-research-portal/proofs/rh-weighted-split.html</code></p>
<p><a href="https://github.com/error-wtf/beweise/blob/@@COMMIT@@/@@SOURCE_REL@@#L34-L38">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/weighted_split.jsonl">Kernel-Pin</a> · <a href="../@@EV@@/source-record.json">Formale Evidenz</a> · <a href="../@@EV@@/negative-controls/run1/reproduction.json">Negativkontrollen</a> · <a href="../@@EV@@/history-verification.json">Historienvergleich</a></p></header>

<section><h2>1. Frage, Bedeutung und exakte Aussage</h2><div class="panel">
<p><strong>Welche Frage beantwortet der Satz?</strong> Wenn zwei reelle Summanden nachweislich nichtnegativ sind und ihre Summe null ist, muss jeder Summand einzeln null sein. Genau diese Ordnungsaussage formalisiert <code>weighted_split</code>.</p>
<p><strong>Warum ist das relevant?</strong> Im Modulkontext wird eine transformierte Gewichtsidentität in zwei Terme aufgespalten. Die Seite zeigt die eigentliche mathematische Argumentation – Nichtnegativität plus Nullsumme – und lässt die Parameter interaktiv untersuchen, statt nur Lean-Quelltext weiterzuschalten.</p>
<p>Für reelle \(S_\Phi,w',w\) lauten die Voraussetzungen und die Konklusion</p>
<p class="formula">\[0\le S_\Phi,\qquad S_\Phi(w')^2+2w^2=0\]</p>
<p class="formula">\[\Longrightarrow\qquad S_\Phi(w')^2=0\quad\text{und}\quad 2w^2=0.\]</p>
<p><strong>Mathematische Schwierigkeit:</strong> Nicht die Algebra allein, sondern die Ordnung auf \(\mathbb R\) ist entscheidend. Ohne \(0\le S_\Phi\) kann ein negativer erster Summand den nichtnegativen zweiten kompensieren. Das Theorem beweist nur die beiden Termgleichungen; \(w=0\) ist nicht Bestandteil seiner formalen Konklusion.</p>
<h3>Originalaussage (Zeilen 34–35)</h3><pre>theorem weighted_split {SΦ w' w : ℝ} (hS : 0 ≤ SΦ)
    (hcoef : SΦ * w' ^ 2 + 2 * w ^ 2 = 0) : SΦ * w' ^ 2 = 0 ∧ 2 * w ^ 2 = 0 := by</pre>
<h3>Elaborierter Kernel-Typ (trustLevel 0, Normalform)</h3><pre>@@ELABORATED@@</pre>
<p><strong>Funktion im Gesamtprojekt:</strong> Der gepinnte HEAD-Scan fand keinen formalen Import oder Theorem-Consumer außerhalb der <code>EnergyReduction.lean</code>-Dateien. Das ist ein begrenzter Scan, kein Beweis über externe Repositories oder die gesamte Historie. Aus diesem Lemma folgt weder RH noch ein M1/T09- oder SSZ-Ergebnis.</p>
</div></section>

<section><h2>2. Voraussetzungen und Definitionen</h2><div class="panel"><ul class="checklist">
<li><code>hS</code>: \(0\le S_\Phi\). Zusammen mit \((w')^2\ge0\) folgt \(A:=S_\Phi(w')^2\ge0\).</li>
<li><code>hcoef</code>: \(A+B=0\) mit \(B:=2w^2\). Wegen \(2>0\) und \(w^2\ge0\) gilt \(B\ge0\).</li>
<li>Die Konklusion ist eine Konjunktion <code>And</code>: \(A=0\) und \(B=0\). Sie behaupten nicht direkt \(S_\Phi=0\), \(w'=0\) oder \(w=0\).</li>
<li><strong>Beide Hypothesen bleiben Voraussetzungen.</strong> Ihre Herleitung aus einem Energie- oder Physikmodell ist auf dieser Seite nicht Gegenstand und wird nicht behauptet.</li>
</ul></div></section>

<section><h2>3. Vollständige menschenlesbare Herleitung</h2><div class="panel">
<ol><li><strong>Ersten Summanden nichtnegativ machen.</strong> Aus \(S_\Phi\ge0\) und \((w')^2\ge0\) folgt durch Multiplikation nichtnegativer reeller Zahlen \(A=S_\Phi(w')^2\ge0\). Das entspricht <code>have h1 ... := by positivity</code>.</li>
<li><strong>Zweiten Summanden nichtnegativ machen.</strong> Aus \(2>0\) und \(w^2\ge0\) folgt \(B=2w^2\ge0\). Das entspricht <code>have h2 ... := by positivity</code>.</li>
<li><strong>Konjunktion aufspalten.</strong> <code>refine ⟨?_, ?_⟩</code> erzeugt didaktisch zwei Teilziele: \(A=0\) und \(B=0\). Dies ist eine Erklärung der Taktik, kein behaupteter InfoTree-Export.</li>
<li><strong>Nullsumme ausnutzen.</strong> Aus \(A+B=0\) folgt \(A=-B\le0\); mit \(A\ge0\) folgt \(A=0\). Analog folgt \(B=-A\le0\); mit \(B\ge0\) folgt \(B=0\). Genau dies schließt <code>&lt;;&gt; linarith</code> für beide Teilziele.</li>
</ol><p>Die Herleitung verwendet keine Division, keine Analysis und keine zusätzliche Annahme. Numerische Beispiele unten sind Illustrationen, kein Ersatz für diese allgemeine Argumentation.</p>
</div></section>

<section id="visualization"><h2>4. Individuelles interaktives mathematisches Labor</h2><div class="panel" id="lab-panel" data-active-step="0">
<p>Verändere \(S_\Phi,w',w\) unabhängig über Zahleneingaben oder Slider. Das Labor berechnet \(A\), \(B\), \(A+B\), das Residuum der veränderten Größe \(A-B\) und den numerischen Hypothesenstatus. Unzulässige und nicht endliche Eingaben werden ausdrücklich gekennzeichnet.</p>
<div class="controls"><label>SΦ <input id="ws-s" type="number" step="any" value="2"></label>
<label>w′ <input id="ws-wp" type="number" step="any" value="0"></label>
<label>w <input id="ws-w" type="number" step="any" value="0"></label></div>
<div class="controls"><label>SΦ Slider <input id="ws-s-slider" type="range" min="-5" max="5" step="0.01" value="2"></label>
<label>w′ Slider <input id="ws-wp-slider" type="range" min="-5" max="5" step="0.01" value="0"></label>
<label>w Slider <input id="ws-w-slider" type="range" min="-5" max="5" step="0.01" value="0"></label></div>
<div class="controls"><button data-ws-preset="zeroS">Gültig SΦ=0</button><button data-ws-preset="positiveS">Gültig SΦ&gt;0</button><button data-ws-preset="negativeS">hS verletzt</button><button data-ws-preset="brokenSum">hcoef verletzt</button><button data-ws-preset="altered">A−B=0 verändert</button><button data-ws-preset="invalid">Nicht endlich</button></div>
<p><span id="ws-applicability" class="badge">numerischer Hypothesenstatus</span> <span id="ws-conclusion" class="badge">Konklusion</span></p>
<div class="grid"><div class="panel"><h3>Terme und Residuen</h3><p>\(A=S_\Phi(w')^2=\) <strong id="ws-a">–</strong></p><p>\(B=2w^2=\) <strong id="ws-b">–</strong></p><p>\(A+B=\) <strong id="ws-sum">–</strong> · \(A-B=\) <strong id="ws-altered">–</strong></p><ul class="checklist"><li>\(S_\Phi\ge0\): <strong id="ws-hs">–</strong></li><li>\(A+B=0\): <strong id="ws-hcoef">–</strong></li></ul></div>
<div class="panel"><h3>Vorzeichen und Nullinie</h3><svg id="ws-plot" viewBox="0 0 640 240" role="img" aria-label="Balken der beiden Summanden und ihrer Summe"><rect class="plot-background" x="0" y="0" width="640" height="240"/><line x1="40" y1="200" x2="600" y2="200" stroke="currentColor"/><line id="ws-zero-line" x1="320" y1="20" x2="320" y2="210" stroke="currentColor" stroke-width="2"/><rect id="ws-bar-a" x="320" y="50" width="0" height="34" fill="#4c78a8"/><rect id="ws-bar-b" x="320" y="110" width="0" height="34" fill="#f58518"/><line id="ws-sum-marker" x1="320" y1="165" x2="320" y2="195" stroke="#54a24b" stroke-width="8"/><text x="42" y="72" fill="currentColor">A</text><text x="42" y="132" fill="currentColor">B</text><text x="42" y="188" fill="currentColor">A+B</text></svg><p class="muted">Blau: \(A\), orange: \(B\), grün: Marker für \(A+B\). Die Skala wird aus den aktuellen endlichen Werten gebildet; das Diagramm ist eine numerische Veranschaulichung.</p></div></div>
<p id="ws-numeric-note" class="muted">Numerische Auswertung mit IEEE-Doubles; Rundungs- und Überlaufgrenzen bleiben sichtbar.</p>
</div></section>

<section id="proof-player"><h2>5. Interaktiver mathematischer Proof Player</h2><div class="panel" tabindex="0" aria-label="Proof Player, Tastatur: Pfeile, Leertaste, R">
<div class="controls"><button id="ws-prev">← Vorheriger</button><button id="ws-next">Nächster →</button><button data-ws-step="0">1 h1</button><button data-ws-step="1">2 h2</button><button data-ws-step="2">3 refine</button><button data-ws-step="3">4 linarith</button><button id="ws-play">Automatisch ▶</button><button id="ws-pause">Pause</button><button id="ws-restart">Neustart</button><button id="ws-fullscreen">Vollbild</button></div>
<label>Tempo (ms) <input id="ws-speed" type="number" min="200" max="10000" step="100" value="1400"></label>
<label>Zeitleiste <input id="ws-timeline" type="range" min="0" max="3" step="1" value="0"></label><span id="ws-step-count">Schritt 1/4</span>
<div class="grid"><div class="panel"><h3 id="step-formula">A≥0</h3><p id="step-note"></p><pre id="step-lean"></pre></div><div class="panel"><h3>Synchronisation</h3><p>Der aktive Schritt hebt die zugehörigen Laborbalken und die Nulllinie hervor. Formeln, Erklärung, Lean-Zeile und aktuellen Werte gehören zum selben didaktischen Schritt.</p><p class="muted">Vier didaktische Schritte entlang des tatsächlichen Beweisskripts; keine erfundenen Lean-InfoTree-Zwischenziele.</p></div></div>
<div class="ws-step" data-formula="A = SΦ·(w′)² ≥ 0" data-note="hS und die Nichtnegativität des Quadrats liefern h1." data-lean="have h1 : 0 ≤ SΦ * w' ^ 2 := by positivity"></div>
<div class="ws-step" data-formula="B = 2·w² ≥ 0" data-note="Die positive Konstante 2 und das Quadrat liefern h2." data-lean="have h2 : 0 ≤ 2 * w ^ 2 := by positivity"></div>
<div class="ws-step" data-formula="A = 0  ∧  B = 0" data-note="refine spaltet die Konjunktion didaktisch in zwei Teilziele." data-lean="refine ⟨?_, ?_⟩"></div>
<div class="ws-step" data-formula="A+B=0, A≥0, B≥0  ⟹  A=0 und B=0" data-note="linarith kombiniert Nullsumme und beide Nichtnegativitäten für beide Teilziele." data-lean="<;> linarith"></div>
</div></section>

<section><h2>6. Beispiele und Grenzfälle</h2><div class="panel"><p>Die folgenden Werte wurden mit exakter rationaler Arithmetik berechnet und vor dem Rendern assertiert. „Anwendbar“ bedeutet hier nur: beide ursprünglichen Hypothesen sind für das Fixture erfüllt.</p>
<div class="table-wrap"><table><thead><tr><th>Fall</th><th>SΦ</th><th>w′</th><th>w</th><th>A</th><th>B</th><th>A+B</th><th>A−B</th><th>anwendbar</th><th>A=0 ∧ B=0</th></tr></thead><tbody>@@EXAMPLES@@</tbody></table></div>
<p><strong>Grenzfälle:</strong> Bei \(S_\Phi=0\) darf \(w'\) beliebig sein, aber \(hcoef\) erzwingt weiterhin \(w=0\). Bei \(S_\Phi>0\) erzwingen die Hypothesen zusätzlich \(w'=0\). Negative \(S_\Phi\) verletzen eine Voraussetzung und sind keine Gegenbeispiele zum Original. Nicht endliche Eingaben sind im Labor nicht anwendbar.</p></div></section>

<section><h2>7. Gegenbeispiele und Negativkontrollen</h2><div class="panel"><ul>
<li><strong>Ohne hS:</strong> \(S_\Phi=-2,w'=w=1\) ergibt \(A+B=-2+2=0\), aber \(A=-2\ne0\). Das widerlegt nur die Aussage ohne \(hS\).</li>
<li><strong>Ohne hcoef:</strong> \(S_\Phi=w'=1,w=0\) erfüllt \(hS\), aber \(A=1\ne0\). Das widerlegt nur die Aussage ohne Nullsumme.</li>
<li><strong>Veränderter Koeffizient:</strong> Bei einer Hypothese \(A-B=0\) statt \(A+B=0\) liefern \(S_\Phi=2,w'=w=1\) zwar \(A-B=0\), aber \(A=B=2\ne0\).</li>
</ul><p>Alle drei Gegenbeispiele zu veränderten Aussagen kompilierten in zwei offiziellen Kontrollläufen. Ein injiziertes Axiom wurde entdeckt und von der Whitelist abgelehnt; <code>sorry</code> und der Originalbeweis bei umgekehrter \(hS\)-Richtung wurden strikt abgelehnt. Ein verworfener Kontrollversuch mit \(2\to3\) nur in <code>hcoef</code> kompilierte weiterhin und wird nicht als Fehlschlag-Nachweis ausgegeben. <strong>Kein Gegenbeispiel zum ursprünglichen Theorem unter beiden Hypothesen wird behauptet.</strong></p></div></section>

<section><h2>8. Formale Verifikation und Provenienz</h2><div class="panel">
<p>Quelldatei: @@SOURCE_BYTES@@ Bytes, SHA-256 <code>@@SOURCE_SHA@@</code>; Theoremblock Zeilen 34–38: 271 Bytes, SHA-256 <code>@@BLOCK_SHA@@</code>; Commit <code>@@COMMIT@@</code>.</p>
<p>Separater Pin <code>data/proof-atlas/kernel-exports/weighted_split.jsonl</code>, SHA-256 <code>@@PIN_SHA@@</code>: 25 typeDeps, 150 proofDeps, genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; kein <code>sorryAx</code>, keine Self-/Sibling-/RH-/Exp-/Log-/Deriv-proofDep.</p>
<p>Fixed Inputs SHA-256 <code>@@FIXED_INPUTS_SHA@@</code> vor den offiziellen Läufen eingefroren. Zwei frische Coordinator-Läufe mit Compile, trustLevel-0-Export und target-first Axiomprobe jeweils Exit 0; sechs Textartefakte und Ziel-<code>olean</code> byte-identisch. Report jeweils <code>@@RUN_SHA@@</code>, <code>olean</code> <code>@@OLEAN_SHA@@</code>. Zwei Kontrollläufe der Revision 2 jeweils <code>@@CONTROL_SHA@@</code>; Kontroll-Inputs <code>@@CONTROL_INPUTS_SHA@@</code>.</p>
<p>@@LEAN_VERSION@@ · Mathlib <code>@@MATHLIB@@</code>. Evidence <code>@@EVIDENCE_SHA@@</code>, Historie <code>@@HISTORY_SHA@@</code>. <strong>Kein Nanoda-Replay, kein Gesamt-Repository-Build, keine externe Drittprüfung und kein InfoTree-Export.</strong></p>
<details><summary>Vollständigen Original-Lean-Code des Moduls anzeigen</summary><pre>@@SOURCE_HTML@@</pre></details>
<details><summary>Exakten Theoremblock anzeigen</summary><pre>@@THEOREM_HTML@@</pre></details>
<details><summary>25 tatsächliche typeDeps</summary><ul>@@TYPE_DEPS@@</ul></details>
<details><summary>150 tatsächliche proofDeps</summary><ul>@@PROOF_DEPS@@</ul></details>
</div></section>

<section><h2>9. Wissenschaftliche Gültigkeitsgrenzen</h2><div class="panel"><ul class="checklist">
<li>Bewiesen ist genau: unter \(hS\) und \(hcoef\) gilt \(A=0\land B=0\).</li><li>Nicht direkt konkludiert wird \(w=0\); eine solche stärkere Aussage wäre gesondert zu formalisieren und zu beweisen.</li>
<li>Nicht hergeleitet werden \(hS\), \(hcoef\), eine Energieidentität, Ableitungen oder physikalische Voraussetzungen.</li><li>Kein RH-, M1/T09- oder SSZ-Abschluss, keine empirische Bestätigung und keine Übertragbarkeit der Kuration auf andere Kopien-IDs.</li>
<li>Die beiden anderen <code>weighted_split</code>-IDs <code>weighted_split-4b551a5d14</code> und <code>weighted_split-6376931dc0</code> bleiben separate offene Verpflichtungen.</li>
</ul></div></section>

<section><h2>10. Historische Entwicklung</h2><div class="panel"><p>Drei per <code>git show</code> erzeugte Snapshots (<code>44bb88e</code> am Build-Pfad, <code>7b90f3a</code> und <code>0bf3722</code> am Zielpfad) sind byte-identisch; auch der 271-Byte-Theoremblock ist jeweils identisch. Das ist Coordinator-Evidenz für diese drei Snapshots, keine allgemeine Versionsunabhängigkeit. Frühere fehlerhafte Erwartungs- und Kontrollversuche bleiben in der Evidence unter <code>failedAttempts</code> sichtbar.</p></div></section>

<section><h2>11. Weiterführende Beweise</h2><div class="panel"><ul><li><a href="rh-energy-reduction.html"><code>energy_reduction-1aed8cb6e3</code></a>: algebraischer Kern desselben Moduls; keine mathematische Abhängigkeit von <code>weighted_split</code>.</li><li><a href="../proof-atlas.html#id=@@ID@@">Proof Atlas: diese Deklaration</a></li><li><a href="../proofs.html">Vollständige Proofs-Bibliothek</a></li><li><a href="../evidence.html">Evidence</a> · <a href="../theory.html">Theory</a> · <a href="../reproducibility.html">Reproducibility</a></li></ul></div></section>

<section lang="en" id="english"><h2>12. Complete English mathematical version</h2><div class="panel">
<h3>Question and exact statement</h3><p>For real \(S_\Phi,w',w\), assume \(0\le S_\Phi\) and \(S_\Phi(w')^2+2w^2=0\). Then <code>weighted_split</code> proves \(S_\Phi(w')^2=0\) and \(2w^2=0\). Write \(A=S_\Phi(w')^2\) and \(B=2w^2\). The theorem concludes the conjunction \(A=0\land B=0\), not directly \(w=0\).</p>
<h3>Complete derivation</h3><ol><li>Since \(S_\Phi\ge0\) and \((w')^2\ge0\), multiplicativity of nonnegative reals gives \(A\ge0\); this is <code>h1</code> by <code>positivity</code>.</li><li>Since \(2>0\) and \(w^2\ge0\), \(B\ge0\); this is <code>h2</code> by <code>positivity</code>.</li><li><code>refine ⟨?_, ?_⟩</code> splits the conjunction into the two goals \(A=0\) and \(B=0\). This is a didactic explanation, not an InfoTree claim.</li><li>From \(A+B=0\), \(A=-B\le0\), and with \(A\ge0\) follows \(A=0\). Similarly \(B=-A\le0\), and with \(B\ge0\) follows \(B=0\). This is the mathematical content closed by <code>linarith</code>.</li></ol>
<h3>Interactive meaning and edge cases</h3><p>The laboratory above independently varies \(S_\Phi,w',w\), recomputes \(A,B,A+B,A-B\), checks both hypotheses numerically, and marks invalid or nonfinite inputs. If \(S_\Phi=0\), \(w'\) may be arbitrary but the zero sum still forces \(w=0\). If \(S_\Phi>0\), the hypotheses also force \(w'=0\). These numerical observations illustrate but do not replace the proof.</p>
<h3>Counterexamples to altered statements only</h3><p>Removing \(hS\) admits \((-2,1,1)\): the sum is zero but \(A=-2\). Removing \(hcoef\) admits \((1,1,0)\): \(hS\) holds but \(A=1\). Changing the hypothesis to \(A-B=0\) admits \((2,1,1)\): \(A-B=0\) but \(A=B=2\). None is a counterexample to the original theorem.</p>
<h3>Formal evidence and limits</h3><p>The separate trustLevel-0 pin has 25 type dependencies and 150 proof dependencies, exactly <code>Classical.choice</code>, <code>Quot.sound</code>, and <code>propext</code>, with no <code>sorryAx</code> or self/sibling/RH/analysis proof dependency. Two fresh official Coordinator compile/export/axiom-probe runs and two revision-2 control runs are byte-identical. No Nanoda replay, whole-repository build, external third-party review, or InfoTree export is claimed. The hypotheses themselves are not derived here; no RH, M1/T09, SSZ, physical, or empirical conclusion follows. The other two copy IDs remain separately open.</p>
</div></section>

<script>
(function(){
'use strict';
var el=function(id){return document.getElementById(id);};
var parameterIds=['ws-s','ws-wp','ws-w'];
var presets={zeroS:[0,3,0],positiveS:[2,0,0],negativeS:[-2,1,1],brokenSum:[1,1,0],altered:[2,1,1],invalid:[Infinity,1,1]};
var currentStep=0,timer=null;
function fmt(x){if(!Number.isFinite(x))return String(x);if(Object.is(x,-0))return '0';return String(Number(x.toFixed(12)));}
function set(id,value){el(id).textContent=fmt(value);}
function updatePlot(a,b,sum,finite){
 var scale=finite?Math.max(Math.abs(a),Math.abs(b),Math.abs(sum),1):1;var factor=250/scale;
 [['ws-bar-a',a,50],['ws-bar-b',b,110]].forEach(function(row){var rect=el(row[0]),v=row[1];if(!finite){rect.setAttribute('width','0');return;}var width=Math.abs(v)*factor;rect.setAttribute('x',String(v>=0?320:320-width));rect.setAttribute('width',String(width));rect.setAttribute('y',String(row[2]));});
 if(finite){var x=320+sum*factor;x=Math.max(40,Math.min(600,x));el('ws-sum-marker').setAttribute('x1',String(x));el('ws-sum-marker').setAttribute('x2',String(x));}else{el('ws-sum-marker').setAttribute('x1','320');el('ws-sum-marker').setAttribute('x2','320');}
}
function update(){
 var values=parameterIds.map(function(id){var raw=el(id).value.trim();return raw===''?NaN:Number(raw);});var s=values[0],wp=values[1],w=values[2];
 var finite=values.every(Number.isFinite);var a=s*wp*wp,b=2*w*w,sum=a+b,altered=a-b;
 var hs=finite&&s>=0,hcoef=finite&&sum===0,applicable=hs&&hcoef;
 set('ws-a',a);set('ws-b',b);set('ws-sum',sum);set('ws-altered',altered);
 el('ws-hs').textContent=finite?(hs?'erfüllt':'verletzt'):'nicht endlich';el('ws-hcoef').textContent=finite?(hcoef?'exakt im Double erfüllt':'verletzt / nicht exakt null'):'nicht endlich';
 el('ws-applicability').textContent=!finite?'NICHT ENDLICH':applicable?'BEIDE HYPOTHESEN NUMERISCH ERFÜLLT':'THEOREM NICHT ANWENDBAR';
 el('ws-conclusion').textContent=applicable?(a===0&&b===0?'A=0 UND B=0 NUMERISCH BESTÄTIGT':'ROUNDING/CONCLUSION CHECK REQUIRED'):'KEINE ORIGINAL-KONKLUSION AUS VERLETZTEN HYPOTHESEN';
 el('ws-numeric-note').textContent=finite?'Numerische Auswertung mit IEEE-Doubles; exakte rationale Fixtures stehen separat in der Tabelle.':'Mindestens ein Wert ist nicht endlich; keine numerische Theoremanwendung.';
 updatePlot(a,b,sum,finite);renderStep(currentStep);
}
var stepNotes=[];
function renderStep(index){
 currentStep=Math.max(0,Math.min(3,index));var steps=document.querySelectorAll('.ws-step');steps.forEach(function(step,i){step.classList.toggle('active',i===currentStep);});
 el('ws-timeline').value=String(currentStep);el('ws-step-count').textContent='Schritt '+(currentStep+1)+'/4';
 document.querySelectorAll('[data-ws-step]').forEach(function(button){button.setAttribute('aria-pressed',Number(button.getAttribute('data-ws-step'))===currentStep?'true':'false');});
 var active=steps[currentStep];el('step-formula').textContent=active.getAttribute('data-formula');el('step-note').textContent=active.getAttribute('data-note');el('step-lean').textContent=active.getAttribute('data-lean');el('lab-panel').setAttribute('data-active-step',String(currentStep));
 el('ws-bar-a').setAttribute('opacity',currentStep===0||currentStep>=2?'1':'.45');el('ws-bar-b').setAttribute('opacity',currentStep===1||currentStep>=2?'1':'.45');el('ws-zero-line').setAttribute('stroke-width',currentStep===3?'6':'2');
}
function stop(){if(timer){clearInterval(timer);timer=null;}el('ws-play').textContent='Automatisch ▶';}
function go(index){stop();renderStep(index);}
function play(){if(timer){stop();return;}el('ws-play').textContent='Pause ⏸';timer=setInterval(function(){if(currentStep>=3){stop();return;}renderStep(currentStep+1);},Math.max(200,Number(el('ws-speed').value)||1400));}
parameterIds.forEach(function(id){el(id).addEventListener('input',function(){el(id+'-slider').value=el(id).value;update();});});
['s','wp','w'].forEach(function(name){el('ws-'+name+'-slider').addEventListener('input',function(){el('ws-'+name).value=el('ws-'+name+'-slider').value;update();});});
document.querySelectorAll('[data-ws-preset]').forEach(function(button){button.addEventListener('click',function(){var values=presets[button.getAttribute('data-ws-preset')];parameterIds.forEach(function(id,i){el(id).value=String(values[i]);el(id+'-slider').value=String(Math.max(-5,Math.min(5,values[i])));});update();});});
el('ws-prev').onclick=function(){go(currentStep-1);};el('ws-next').onclick=function(){go(currentStep+1);};el('ws-restart').onclick=function(){go(0);};el('ws-play').onclick=play;el('ws-pause').onclick=stop;
el('ws-timeline').oninput=function(){go(Number(el('ws-timeline').value));};document.querySelectorAll('[data-ws-step]').forEach(function(button){button.onclick=function(){go(Number(button.getAttribute('data-ws-step')));};});
el('ws-fullscreen').onclick=async function(){var root=el('proof-player');if(document.fullscreenElement){await document.exitFullscreen();}else if(root.requestFullscreen){await root.requestFullscreen();}};
el('proof-player').addEventListener('keydown',function(event){if(event.key==='ArrowRight'){event.preventDefault();go(currentStep+1);}if(event.key==='ArrowLeft'){event.preventDefault();go(currentStep-1);}if(event.key===' '){event.preventDefault();play();}if(event.key==='r'||event.key==='R'){go(0);}});
update();renderStep(0);
})();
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
