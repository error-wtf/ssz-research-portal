#!/usr/bin/env python3
"""Build the individual exp_bound_small research page from pinned evidence.

The Lean record is extracted from the two existing EndpointBounds runs.  This
builder does not claim a new kernel run and fails closed on source, pin, type,
dependency, or numerical-fixture changes.
"""
from __future__ import annotations

import hashlib
import html
import json
import math
import os
from pathlib import Path

from portal_shell import migrate_html

ROOT = Path(__file__).resolve().parent.parent
REPO = Path(os.environ.get("BEWEISE_REPO", str(ROOT.parent / "beweise-repo")))
SOURCE_REL = "eigen/riemann/lean-bridge/EndpointBounds.lean"
SOURCE_SHA = "132b188d2643eacb21e025ed2cb0b453256f4257fc6483398126cf0e4c33a430"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
ID = "exp_bound_small-0fd7029226"
PIN_REL = "data/proof-atlas/kernel-exports/exp_bound_small.jsonl"
PIN_SHA = "4fde57ea4a1c2be6cc7c9b3d47cb4c21393732a5e552e6a2d72bda9cee38beac"
EV_REL = "data/proof-atlas/evidence/exp_bound_small_0fd7029226_0bf3722"
OLD_EV_REL = "data/proof-atlas/evidence/endpoint_c_positive_132b188d_0bf3722"
OUT = ROOT / "proofs/rh-exp-bound-small.html"
BLOCK_SHA = "1ceb5b7e8a2af7dda8fe56bea66366f4b7f4b99c84c1f6c5fbdbfd3ea5c7f007"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fmt(value: float) -> str:
    if not math.isfinite(value):
        return str(value)
    return format(value, ".15g")


def calculate(c: float, beta: float, eps: float, r: float, m: float) -> dict[str, float]:
    threshold = math.log(c / eps) / (2 * beta)
    bound = c * math.exp(-(2 * beta * r))
    return {
        "threshold": threshold,
        "bound": bound,
        "ratio": c / eps,
        "exp_positive": math.exp(2 * beta * r),
        "eps_over_c": eps / c,
        "abs_m": abs(m),
        "r_residual": r - threshold,
        "bound_residual": bound - eps,
        "m_residual": abs(m) - eps,
    }


def main() -> int:
    source_path = REPO / SOURCE_REL
    source_bytes = source_path.read_bytes()
    source = source_bytes.decode("utf-8")
    assert sha(source_path) == SOURCE_SHA
    assert len(source_bytes) == 2413
    theorem_bytes = b"".join(source_bytes.splitlines(keepends=True)[33:50])
    assert len(theorem_bytes) == 872
    assert hashlib.sha256(theorem_bytes).hexdigest() == BLOCK_SHA
    theorem_source = theorem_bytes.decode("utf-8")

    pin_path = ROOT / PIN_REL
    assert sha(pin_path) == PIN_SHA
    pin_lines = pin_path.read_text(encoding="utf-8").splitlines()
    assert pin_lines[0] == "KERNEL_EXPORT_BEGIN" and pin_lines[-1] == "KERNEL_EXPORT_END 1"
    records = [json.loads(line) for line in pin_lines if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == "exp_bound_small" and rec["module"] == "EndpointBounds"
    assert rec["kind"] == "theorem" and not rec["isPrivate"] and not rec["isInternal"]
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert len(rec["typeDeps"]) == 28 and len(rec["proofDeps"]) == 236
    assert "Real.exp" in rec["typeDeps"] and "Real.log" in rec["typeDeps"]
    assert "Real.exp_le_exp" in rec["proofDeps"] and "Real.exp_log" in rec["proofDeps"]
    assert "div_le_iff₀" in rec["proofDeps"] and "one_div_le_one_div" in rec["proofDeps"]
    assert "mul_le_mul_of_nonneg_left" in rec["proofDeps"]
    assert "exp_bound_small" not in rec["proofDeps"]
    assert "endpoint_C_positive" not in rec["proofDeps"]
    assert "sorryAx" not in rec["axioms"]

    ev = ROOT / EV_REL
    old_ev = ROOT / OLD_EV_REL
    evidence = json.loads((ev / "source-record.json").read_text(encoding="utf-8"))
    history = json.loads((ev / "history-verification.json").read_text(encoding="utf-8"))
    assert evidence["recordsDeepEqual"] is True
    assert evidence["record"]["elaboratedType"] == rec["elaboratedType"]
    assert evidence["record"]["typeDepCount"] == 28
    assert evidence["record"]["proofDepCount"] == 236
    assert evidence["pin"]["sha256"] == PIN_SHA
    assert history["theoremBlockSha256"] == BLOCK_SHA
    assert len(history["results"]) == 3
    raw_records = []
    for run in ("run1", "run2"):
        raw_path = old_ev / run / "kernel-export.raw.log"
        found = [json.loads(line) for line in raw_path.read_text(encoding="utf-8").splitlines()
                 if line.startswith("{") and json.loads(line).get("name") == "exp_bound_small"]
        assert len(found) == 1
        raw_records.append(found[0])
        report = json.loads((old_ev / run / "reproduction.json").read_text(encoding="utf-8"))
        assert report["ok"] and report["noSorryAx"]
        assert report["sourceSha256"] == SOURCE_SHA and report["sourceCommit"] == COMMIT
        assert report["targetRecord"]["name"] == "endpoint_C_positive"
    assert raw_records[0] == raw_records[1] == rec

    # Fixed numerical fixtures: these are implementation checks, not proofs.
    standard = calculate(2, .5, .25, 2.1, .24)
    assert math.isclose(standard["threshold"], 2.0794415416798357, rel_tol=0, abs_tol=1e-15)
    assert math.isclose(standard["bound"], 0.2449128565059638, rel_tol=0, abs_tol=1e-15)
    second = calculate(1, 1, .5, .35, .49)
    assert math.isclose(second["threshold"], 0.34657359027997264, rel_tol=0, abs_tol=1e-15)
    assert math.isclose(second["bound"], 0.4965853037914095, rel_tol=0, abs_tol=1e-15)
    negative = calculate(.5, 2, 1, 0, .5)
    assert math.isclose(negative["threshold"], -0.17328679513998632, rel_tol=0, abs_tol=1e-15)
    assert negative["bound"] == .5
    below = calculate(2, .5, .25, 1, .7)
    assert below["r_residual"] < 0 and below["bound"] > .25 and abs(.7) > .25
    tight_r = math.log(2 / .25) / (2 * .5)
    tight = calculate(2, .5, .25, tight_r, .25)
    assert abs(tight["r_residual"]) == 0
    assert abs(tight["bound_residual"]) < 1e-15

    try:
        import mpmath as mp
        mp.mp.dps = 60
        c, beta, eps = mp.mpf(2), mp.mpf("0.5"), mp.mpf("0.25")
        high_r = mp.log(c / eps) / (2 * beta)
        high_bound = c * mp.exp(-(2 * beta * high_r))
        high_residual = high_bound - eps
        high_r_text = mp.nstr(high_r, 55)
        high_residual_text = mp.nstr(high_residual, 12)
        assert abs(high_residual) < mp.mpf("1e-55")
    except ImportError:
        high_r_text = "mpmath nicht verfügbar – kein Hochpräzisionsnachweis"
        high_residual_text = "nicht berechnet"

    type_deps = "".join(f"<li><code>{html.escape(dep)}</code></li>" for dep in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(dep)}</code></li>" for dep in rec["proofDeps"])
    rows = []
    for name, args in (
        ("Standard", (2, .5, .25, 2.1, .24)),
        ("Zweiter gültiger Fall", (1, 1, .5, .35, .49)),
        ("Negative Schwelle", (.5, 2, 1, 0, .5)),
        ("Unter der Schwelle – nicht anwendbar", (2, .5, .25, 1, .7)),
    ):
        got = calculate(*args)
        c, beta, eps, r, m = args
        hr = r >= got["threshold"]
        hb = abs(m) <= got["bound"]
        conclusion = abs(m) <= eps
        rows.append(
            "<tr><td>" + html.escape(name) + "</td><td>" + "/".join(fmt(x) for x in args) +
            "</td><td>" + fmt(got["threshold"]) + "</td><td>" + fmt(got["bound"]) +
            "</td><td>" + str(hr).lower() + "</td><td>" + str(hb).lower() +
            "</td><td>" + str(conclusion).lower() + "</td></tr>"
        )
    examples_html = "".join(rows)

    replacements = {
        "@@ID@@": ID,
        "@@SOURCE_SHA@@": SOURCE_SHA,
        "@@SOURCE_REL@@": SOURCE_REL,
        "@@COMMIT@@": COMMIT,
        "@@EV@@": EV_REL,
        "@@OLD_EV@@": OLD_EV_REL,
        "@@PIN_SHA@@": PIN_SHA,
        "@@BLOCK_SHA@@": BLOCK_SHA,
        "@@ELABORATED@@": html.escape(rec["elaboratedType"]),
        "@@TYPE_DEPS@@": type_deps,
        "@@PROOF_DEPS@@": proof_deps,
        "@@SOURCE_BYTES@@": str(len(source_bytes)),
        "@@SOURCE_HTML@@": html.escape(source),
        "@@THEOREM_HTML@@": html.escape(theorem_source),
        "@@LEAN_VERSION@@": html.escape(evidence["leanVersion"]),
        "@@MATHLIB@@": evidence["mathlibRevision"],
        "@@EXAMPLES@@": examples_html,
        "@@HIGH_R@@": html.escape(high_r_text),
        "@@HIGH_RESIDUAL@@": html.escape(high_residual_text),
        "@@EVIDENCE_SHA@@": sha(ev / "source-record.json"),
        "@@HISTORY_SHA@@": sha(ev / "history-verification.json"),
    }
    page = r"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico"><title>exp_bound_small – exponentielle Dominanz erzwingt |M| ≤ ε</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html#id=@@ID@@">Proof Atlas: @@ID@@</a> · <a href="../index.html">Portal-Übersicht</a> · <a href="rh-endpoint-c-positive.html">Schwester theorem endpoint_C_positive</a></nav>
<header id="theorem-detail"><span class="badge">VORHANDENER KERNEL-EXPORT · NUR DIESE DEKLARATION</span>
<h1><code>exp_bound_small</code></h1>
<p class="muted">Individuelle deutsche und englische Forschungsseite · beweise@<code>0bf3722</code> · <code>eigen/riemann/lean-bridge/EndpointBounds.lean:34–50</code><br>
Quell-SHA-256: <code>@@SOURCE_SHA@@</code> · deklarations-ID: <code>@@ID@@</code><br>
Permanente Ziel-URL: <code>https://error-wtf.github.io/ssz-research-portal/proofs/rh-exp-bound-small.html</code></p>
<p><a href="https://github.com/error-wtf/beweise/blob/@@COMMIT@@/@@SOURCE_REL@@#L34-L50">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/exp_bound_small.jsonl">Separater Kernel-Pin</a> · <a href="../@@EV@@/source-record.json">Herkunfts- und Record-Nachweis</a> · <a href="../@@EV@@/history-verification.json">Historienvergleich</a></p></header>

<section><h2>1. Frage, Bedeutung und exakte Aussage</h2><div class="panel">
<p><strong>Welche Frage beantwortet der Satz?</strong> Wenn eine Größe \(M\) betragsmäßig durch eine exponentiell abfallende Schranke kontrolliert wird, ab welchem \(R\) ist sie dann sicher höchstens \(\varepsilon\) groß? Die Antwort ist die explizit aus \(C,\beta,\varepsilon\) berechnete Schwelle \(R_*=\log(C/\varepsilon)/(2\beta)\).</p>
<p><strong>Warum ist das relevant?</strong> Im Modulkontext dient die Aussage dazu, einen exponentiell dominierten Randterm unter eine vorgegebene Fehlerschranke zu drücken. Das ist ein elementarer Analysis-/Ordnungsbaustein. Die Voraussetzung <code>hbound</code> wird hier <strong>nicht</strong> hergeleitet; sie bleibt eine Annahme des Theorems.</p>
<p>Für reelle \(M,C,R,\beta,\varepsilon\) mit \(C&gt;0\), \(\beta&gt;0\), \(\varepsilon&gt;0\), \(R\ge R_*\) und \(|M|\le C e^{-2\beta R}\) gilt:</p>
<p class="formula">\[|M|\le C e^{-2\beta R}\le C\frac{\varepsilon}{C}=\varepsilon.\]</p>
<p>Die mathematische Schwierigkeit liegt nicht in einer neuen RH-Idee, sondern in der korrekten Kette aus Logarithmus-Monotonie, Exponential-Monotonie, Kehrwert-Ungleichung und Multiplikation mit der nichtnegativen Konstanten \(C\). Alle Quantoren und Voraussetzungen bleiben in der formalen Aussage sichtbar.</p>
<h3>Originalaussage (Zeilen 34–36)</h3><pre>theorem exp_bound_small {M C R β ε : ℝ} (hC : 0 &lt; C) (hβ : 0 &lt; β) (hε : 0 &lt; ε)
    (hR : Real.log (C / ε) / (2 * β) ≤ R)
    (hbound : |M| ≤ C * Real.exp (-(2 * β * R))) : |M| ≤ ε := by</pre>
<h3>Elaborierter Kernel-Typ (trustLevel 0, Normalform)</h3><pre>@@ELABORATED@@</pre>
<ul class="checklist"><li><code>hC</code>, <code>hβ</code>, <code>hε</code>: positive Konstanten; insbesondere sind \(C/\varepsilon\) und \(2\beta\) positiv.</li><li><code>hR</code>: \(R\) liegt rechts der Schwelle; bei negativer Schwelle kann auch \(R=0\) zulässig sein.</li><li><code>hbound</code>: die exponentielle Dominanz ist eine Voraussetzung, kein auf dieser Seite bewiesenes Zertifikat.</li></ul>
<p><strong>Funktion im Gesamtprojekt:</strong> Das Schwester theorem <a href="rh-endpoint-c-positive.html"><code>endpoint_C_positive</code></a> zeigt die Positivität einer konkreten Konstanten. <code>exp_bound_small</code> verwendet diese Konstante nicht direkt und beweist auch nicht deren Existenz in einer Anwendung. Keine RH-Aussage, keine physikalische Auswahl und keine empirische Bestätigung folgt allein aus diesem Lemma.</p>
</div></section>

<section id="visualization"><h2>2. Interaktives mathematisches Labor</h2><div class="panel" id="lab-panel" data-active-step="0">
<p>Verändere \(C,\beta,\varepsilon,R,M\) unabhängig. Die Zahleneingaben erlauben bewusst auch unzulässige Werte. Der Schieberegler für \(R\) und das Zahlenfeld sind synchronisiert. Alle angezeigten Werte werden im Browser neu berechnet; die Grafik ist eine numerische Illustration, kein Beweisersatz.</p>
<div class="controls"><label>C <input id="exp-c" type="number" step="any" value="2"></label>
<label>β <input id="exp-beta" type="number" step="any" value="0.5"></label>
<label>ε <input id="exp-eps" type="number" step="any" value="0.25"></label>
<label>M <input id="exp-m" type="number" step="any" value="0.24"></label></div>
<div class="controls"><label>R (Zahl) <input id="exp-r" type="number" step="any" value="2.1"></label>
<label>R (Slider, dynamischer Bereich) <input id="exp-r-slider" type="range" min="-2" max="6" step="0.001" value="2.1"></label></div>
<p class="small muted">Der Slider erweitert seinen Bereich bei endlichem R automatisch auf mindestens [−2,6] und auf den aktuellen Wert; bei nicht endlichem R wird er deaktiviert. Das Zahlenfeld und alle Berechnungen verwenden denselben R-Wert.</p>
<div class="controls"><button data-exp-preset="standard">Standard</button><button data-exp-preset="second">Zweiter Fall</button><button data-exp-preset="threshold">Schwelle / Gleichheit</button><button data-exp-preset="negative">Negative Schwelle</button><button data-exp-preset="below">Unter Schwelle</button><button data-exp-preset="invalid">β = 0</button></div>
<p><span id="exp-applicability" class="badge">numerischer Hypothesenstatus</span> <span id="exp-conclusion" class="badge">Schluss</span></p>
<ul class="checklist"><li>hC (C&gt;0): <strong id="exp-hc">–</strong></li><li>hβ (β&gt;0): <strong id="exp-hbeta">–</strong></li><li>hε (ε&gt;0): <strong id="exp-heps">–</strong></li><li>hR (R≥R*): <strong id="exp-hr">–</strong></li><li>hbound (|M|≤B): <strong id="exp-hbound">–</strong></li></ul>
<div class="grid"><div class="panel"><h3>Schwelle und Exponentialterm</h3><p class="formula">R_* = log(C/ε)/(2β)</p><p id="exp-threshold" class="formula">–</p><p>2βR = <span id="exp-two-beta-r">–</span><br>C/ε = <span id="exp-ratio">–</span><br>exp(2βR) = <span id="exp-positive">–</span></p></div>
<div class="panel"><h3>Schranke und Residuen</h3><p class="formula">B = C·exp(−2βR)</p><p id="exp-bound" class="formula">–</p><p>ε/C = <span id="exp-eps-c">–</span><br>R−R_* = <span id="exp-r-residual">–</span><br>B−ε = <span id="exp-bound-residual">–</span><br>|M|−ε = <span id="exp-m-residual">–</span></p></div></div>
<svg id="exp-plot" viewBox="0 0 760 300" role="img" aria-label="Exponentielle Schranke gegen R mit Schwelle und Epsilon-Linie">
<text x="20" y="22" class="label">B(R)=C·exp(−2βR); vertikal: R_*; horizontal: ε; Punkt: aktuelles (R,B)</text>
<line id="exp-axis-x" x1="65" y1="255" x2="735" y2="255" stroke="#8ea4c7"/><line id="exp-axis-y" x1="65" y1="35" x2="65" y2="255" stroke="#8ea4c7"/>
<path id="exp-curve" fill="none" stroke="#78dce8" stroke-width="3" d=""/>
<line id="exp-threshold-line" x1="0" y1="35" x2="0" y2="255" stroke="#ffcc66" stroke-width="2"/>
<line id="exp-eps-line" x1="65" y1="0" x2="735" y2="0" stroke="#7ee2a8" stroke-width="2" stroke-dasharray="6 4"/>
<circle id="exp-current-point" cx="0" cy="0" r="7" fill="#ffcc66"/>
<text id="exp-plot-label" x="75" y="280" class="label">–</text></svg>
<pre id="exp-calc" class="viz-output"></pre>
<p class="small"><strong>Numerik:</strong> Vergleiche verwenden eine ausdrücklich angezeigte relative/absolute Toleranz von \(10^{-12}\), nur um Gleitkomma-Grenzfälle sichtbar zu machen. „Numerisch erfüllt“ ist keine neue formale Verifikation. Bei Overflow, undefiniertem Logarithmus oder verletzten Hypothesen wird das Theorem als nicht anwendbar gekennzeichnet. Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: hkey</span> · <span id="lab-step-note">Schwelle und hR</span></p>
</div></section>

<section id="proof-player" class="exp-player" tabindex="0"><h2>3. Vollständige Herleitung mit Proof Player (5 didaktische Schritte)</h2><div class="panel">
<p class="small muted"><strong>Ehrlichkeitsvermerk:</strong> Diese fünf Schritte strukturieren die Originalzeilen 37–50 didaktisch. Sie sind <strong>keine</strong> angeblich aus einem Lean-InfoTree exportierten <code>goalsBefore</code>/<code>goalsAfter</code>; ein solcher Export liegt für diese Seite nicht vor. Die Live-Anzeigen synchronisieren Formel, Erklärung, Operation, Parameterstatus, Visualisierung und Originalcode.</p>
<div class="controls"><button id="exp-prev">◀ Zurück</button><button id="exp-next">Weiter ▶</button><button id="exp-play">Automatisch ▶</button><button id="exp-pause">Pause ⏸</button><button id="exp-restart">↺ Neustart</button><button id="exp-fullscreen">Vollbild</button><label>Tempo <input id="exp-speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="exp-step-count"></span></div>
<div class="controls" aria-label="Direkte Schrittauswahl"><button data-exp-step="0">1 hkey</button><button data-exp-step="1">2 h2</button><button data-exp-step="2">3 h3</button><button data-exp-step="3">4 calc</button><button data-exp-step="4">5 Schluss</button></div>
<input id="exp-timeline" type="range" min="0" max="4" value="0" aria-label="Beweisschritt-Zeitleiste">
<article class="step active exp-step" data-formula="Schritt 1: hkey – Logarithmus-Schwelle umformen"><h3>1. <code>hkey</code>: die Schwelle multiplizieren</h3><p class="formula">\[\frac{\log(C/\varepsilon)}{2\beta}\le R\ \Longrightarrow\ \log(C/\varepsilon)\le2\beta R.\]</p><p>Weil \(2\beta&gt;0\), darf die Division mit <code>div_le_iff₀</code> in eine Multiplikation umgewandelt werden. <code>mul_comm</code> bringt \(R(2\beta)\) in die benötigte Form \(2\beta R\). Live-Bezug: Schwelle und hR im Labor.</p><pre>have hkey : Real.log (C / ε) ≤ 2 * β * R := by
  rw [div_le_iff₀ (by linarith : (0:ℝ) &lt; 2 * β)] at hR
  exact hR.trans_eq (mul_comm R (2 * β))</pre></article>
<article class="step exp-step" data-formula="Schritt 2: h2 – Monotonie von exp"><h3>2. <code>h2</code>: vom Logarithmus zum Exponentialvergleich</h3><p class="formula">\[C/\varepsilon=\exp(\log(C/\varepsilon))\le\exp(2\beta R).\]</p><p><code>Real.exp_log</code> benötigt \(C/\varepsilon&gt;0\), also hC und hε. Danach liefert <code>Real.exp_le_exp.mpr hkey</code> die Monotonie. Live-Bezug: Kurve und positiver Exponentialterm.</p><pre>have h2 : C / ε ≤ Real.exp (2 * β * R) := by
  rw [← Real.exp_log (div_pos hC hε)]
  exact Real.exp_le_exp.mpr hkey</pre></article>
<article class="step exp-step" data-formula="Schritt 3: h3 – Kehrwerte umdrehen die Ungleichung"><h3>3. <code>h3</code>: die negative Exponentialschranke</h3><p class="formula">\[e^{-2\beta R}=\frac1{e^{2\beta R}}\le\frac1{C/\varepsilon}=\frac{\varepsilon}{C}.\]</p><p><code>Real.exp_neg</code> und <code>one_div</code> schreiben die linke Seite um. <code>hE</code> beweist die rechte Identität mit <code>field_simp</code>. Da beide Nenner positiv sind, dreht <code>one_div_le_one_div</code> die Ungleichung korrekt um. Live-Bezug: ε-Linie und B−ε.</p><pre>have h3 : Real.exp (-(2 * β * R)) ≤ ε / C := by
  rw [Real.exp_neg, ← one_div]
  have hE : ε / C = 1 / (C / ε) := by field_simp
  rw [hE]
  exact (one_div_le_one_div (Real.exp_pos (2 * β * R)) (div_pos hC hε)).mpr h2</pre></article>
<article class="step exp-step" data-formula="Schritt 4: calc – hbound und Multiplikation mit C"><h3>4. Die ersten beiden <code>calc</code>-Schritte</h3><p class="formula">\[|M|\le C e^{-2\beta R}\le C(\varepsilon/C).\]</p><p>Der erste Schritt ist genau <code>hbound</code>. Für den zweiten wird h3 mit <code>mul_le_mul_of_nonneg_left</code> und <code>hC.le</code> multipliziert; die Nichtnegativität von C ist hier wesentlich. Live-Bezug: aktueller Punkt und hbound.</p><pre>calc |M| ≤ C * Real.exp (-(2 * β * R)) := hbound
  _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left h3 hC.le</pre></article>
<article class="step exp-step" data-formula="Schritt 5: calc – C·(ε/C)=ε und Transitivität"><h3>5. Kürzen und Schluss</h3><p class="formula">\[C(\varepsilon/C)=\varepsilon\quad\Longrightarrow\quad |M|\le\varepsilon.\]</p><p><code>field_simp</code> verwendet \(C\ne0\) aus hC. Die <code>calc</code>-Kette verbindet die drei Relationen transitiv. Live-Bezug: Schlussbadge und |M|−ε. Ein numerisch bestätigter Punkt ersetzt diesen allgemeinen Beweis nicht.</p><pre>  _ = ε := by field_simp</pre></article>
</div></section>

<section><h2>4. Berechnete Beispiele und Grenzfälle</h2><div class="panel">
<p>Die folgenden Werte wurden beim Bau unabhängig mit Python-Double berechnet und durch Assertions gepinnt. Spalten: <code>C, β, ε, R, M</code>; danach \(R_*\), \(B\), hR, hbound und die numerische Konklusion. Sie sind Beispiele, keine universellen Beweise.</p>
<table><thead><tr><th>Fall</th><th>C, β, ε, R, M</th><th>R_* </th><th>B</th><th>hR</th><th>hbound</th><th>|M|≤ε</th></tr></thead><tbody>@@EXAMPLES@@</tbody></table>
<div class="grid"><div class="panel"><h3>Gleichheit an der Schwelle</h3><p>Für \(C=2,\beta=1/2,\varepsilon=1/4\) ist \(R_*=\log 8\). Mit 60 Dezimalstellen ergibt die unabhängige <code>mpmath</code>-Kontrolle:</p><p class="formula">R_* = @@HIGH_R@@</p><p>Residuum \(B-\varepsilon\) = <code>@@HIGH_RESIDUAL@@</code>. Das kleine Residuum ist Rundung der endlichen Präzision; die exakte Gleichheit folgt aus \(e^{\log(C/\varepsilon)}=C/\varepsilon\), nicht aus dem Zahlenwert.</p></div>
<div class="panel"><h3>Nicht anwendbar ist kein Gegenbeispiel</h3><p>Im Preset „Unter Schwelle“ ist \(R=1&lt;R_*\), \(B\approx0.7357588823428847&gt;\varepsilon\) und \(|M|=0.7&gt;\varepsilon\). Weil hR verletzt ist, sagt das Theorem hier nichts. Das ist <strong>kein Gegenbeispiel</strong>.</p><p>Bei \(\beta=0\) ist bereits die Division durch \(2\beta\) in hR nicht im vorgesehenen positiven Bereich; das Labor markiert die Verletzung, statt einen totalisierten Lean-Wert als Mathematik auszugeben.</p></div></div>
<p><strong>Weitere Grenzfälle:</strong> Für \(R\to\infty\) fällt \(B\) bei \(\beta&gt;0\) exponentiell; für \(R\to-\infty\) wächst sie. Für \(C/\varepsilon&lt;1\) ist \(R_*&lt;0\), weshalb auch negative oder null \(R\) die Schwelle erfüllen können. Für \(\varepsilon\to0^+\) wächst \(R_*\) typischerweise logarithmisch. Diese Beobachtungen werden im Labor nur numerisch veranschaulicht und nicht als zusätzliche formale Theoreme ausgegeben.</p>
</div></section>

<section><h2>5. Gegenbeispiele, Voraussetzungen und Gültigkeitsgrenzen</h2><div class="panel">
<p>Es wird <strong>kein Gegenbeispiel zum korrekt angewandten Theorem</strong> behauptet: Die Herleitung zeigt, dass unter allen fünf Voraussetzungen die Konklusion folgt. Die Presets außerhalb der Hypothesen testen stattdessen die Anwendbarkeit und verhindern eine stillschweigende Verallgemeinerung.</p>
<ul><li>Ohne hR kann die exponentielle Schranke oberhalb von ε liegen; das Preset „Unter Schwelle“ demonstriert genau diesen nicht anwendbaren Fall.</li><li>Ohne hbound fehlt die Verbindung zwischen \(|M|\) und der Exponentialfunktion vollständig. Die Seite beweist diese Voraussetzung nicht.</li><li>Ohne positive C/β/ε sind Logarithmus, Division und Kehrwertargument nicht in der behaupteten Form verfügbar.</li><li>Die Aussage ist eine obere Schranke für <em>ein</em> \(M\) bei festem \(R\). Sie beweist keine gleichmäßige Konvergenz über ein Intervall und keine Existenz eines solchen \(M\).</li></ul>
<p><strong>Was wurde nicht bewiesen?</strong> Keine Herleitung der exponentiellen Dominanz aus einem physikalischen oder zahlentheoretischen Modell, keine Zertifikatskette, keine RH-Aussage, keine Aussage über Nullstellen und keine empirische Vorhersage. Eine geometrische oder physikalische Analogie wird nicht als zusätzlicher Beweis verwendet.</p>
</div></section>

<section><h2>6. Formale Verifikation, Abhängigkeiten und Axiome</h2><div class="panel">
<p><strong>Evidence-Status:</strong> Der separate Pin wird aus zwei bereits vorhandenen, byte-identischen <code>EndpointBounds</code>-Modul-Läufen extrahiert. Das ist <strong>kein neuer Kernel-Replay</strong>. Die Byte-Identität belegt wiederholbare Artefakte, aber keine nachweisbar prozessual unabhängige Ausführung. Die Originalreports haben <code>targetRecord=endpoint_C_positive</code>; ihr <code>recordEqualsPin</code> bezieht sich daher nicht auf diesen neuen Deklarations-Pin. Der Abgleich für <code>exp_bound_small</code> erfolgt direkt zwischen beiden Raw-Logs und dem separaten Pin. Der Herkunftsnachweis <a href="../@@EV@@/source-record.json">source-record.json</a> hat SHA-256 <code>@@EVIDENCE_SHA@@</code>.</p>
<table><tr><th>Prüfung</th><th>Tatsächlicher Beleg und Grenze</th></tr>
<tr><td>Quellrevision</td><td><code>@@COMMIT@@</code>, Datei <code>@@SOURCE_REL@@</code>, 2.413 Bytes, SHA-256 <code>@@SOURCE_SHA@@</code>; Theoremblock Zeilen 34–50: 872 Bytes, SHA-256 <code>@@BLOCK_SHA@@</code>.</td></tr>
<tr><td>Kernel-Record</td><td><a href="../data/proof-atlas/kernel-exports/exp_bound_small.jsonl">exp_bound_small.jsonl</a>, SHA-256 <code>@@PIN_SHA@@</code>; trustLevel-0-Normalform, 28 typeDeps und 236 proofDeps; beide Raw-Records deep-gleich.</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; kein <code>sorryAx</code>. Die vorhandene Modul-Axiomprobe umfasst beide Theoreme, ist aber nicht als neuer deklarationsspezifischer Replay ausgegeben.</td></tr>
<tr><td>Toolchain</td><td>@@LEAN_VERSION@@<br>Mathlib-Revision <code>@@MATHLIB@@</code>. Build-Identität und Paketrevisionen stehen in den verlinkten Originalreports.</td></tr>
<tr><td>Vorhandene Läufe</td><td><a href="../@@OLD_EV@@/run1/reproduction.json">run1/reproduction.json</a> · <a href="../@@OLD_EV@@/run2/reproduction.json">run2/reproduction.json</a> · <a href="../@@OLD_EV@@/run1/compile.log">compile.log</a> · <a href="../@@OLD_EV@@/run1/kernel-export.raw.log">kernel-export.raw.log</a> · <a href="../@@OLD_EV@@/run1/axiom-probe.log">axiom-probe.log</a>. Exit-Codes und Hashes sind in <a href="../@@EV@@/source-record.json">source-record.json</a> gepinnt.</td></tr>
<tr><td>Nicht behauptet</td><td>Kein neuer Compile/Replay für diese Seite, kein Nanoda-Replay, kein Gesamt-Repository-Build, keine externe Drittprüfung und keine öffentliche Verifikation vor dem separaten Deployment-Schritt.</td></tr></table>
<p><strong>Direkte mathematische Bestandteile:</strong> Unter den 236 proofDeps sind unter anderem <code>Real.exp</code>, <code>Real.log</code>, <code>Real.exp_log</code>, <code>Real.exp_le_exp</code>, <code>Real.exp_pos</code>, <code>div_le_iff₀</code>, <code>one_div_le_one_div</code>, <code>mul_le_mul_of_nonneg_left</code>, <code>field_simp</code>-Komponenten und Ordnungs-/Typklassen. Weder <code>exp_bound_small</code> selbst noch <code>endpoint_C_positive</code> ist eine proofDep; es gibt also keine direkte Selbst- oder Schwester theorem-Zirkularität im exportierten Record.</p>
<details><summary>typeDeps (28 Einträge, vollständig)</summary><ul>@@TYPE_DEPS@@</ul></details>
<details><summary>proofDeps (236 Einträge, vollständig)</summary><ul>@@PROOF_DEPS@@</ul></details>
</div></section>

<section><h2>7. Vollständiger Original-Lean-Code</h2><div class="panel">
<p>Die gesamte Datei ist byte-exakt aus der gepinnten Quelle eingebettet. Der Zielblock ist zusätzlich oben und im Proof Player zeilengetreu sichtbar; die Modul-Doku und das Schwester theorem bleiben zur transparenten Herkunft erhalten.</p>
<details><summary>Theoremblock Zeilen 34–50</summary><pre>@@THEOREM_HTML@@</pre></details>
<details><summary>Gesamte EndpointBounds.lean (@@SOURCE_BYTES@@ Bytes)</summary><pre>@@SOURCE_HTML@@</pre></details>
</div></section>

<section><h2>8. Historische Entwicklung und verwandte Beweise</h2><div class="panel">
<p>Der 872-Byte-Theoremblock ist in den drei bereits versionierten Snapshots byte-identisch: <code>44bb88e</code> unter <strong>projekte/mathverify/Mathverify/EndpointBounds.lean</strong>, <code>7b90f3a</code> und HEAD unter <strong>eigen/riemann/lean-bridge/EndpointBounds.lean</strong>. Der frühere Pfad wird nicht als früherer lean-bridge-Pfad ausgegeben. Details und Hashes: <a href="../@@EV@@/history-verification.json">history-verification.json</a> (<code>@@HISTORY_SHA@@</code>). Andere Kopien-IDs werden nicht mitabgeschlossen.</p>
<p><strong>Verwandter Beweis:</strong> <a href="rh-endpoint-c-positive.html"><code>endpoint_C_positive</code></a> behandelt die Positivität der Konstanten in derselben Datei. <code>exp_bound_small</code> importiert oder verwendet dieses Theorem nicht direkt. <strong>Historie bedeutet nicht Versionsunabhängigkeit:</strong> Der externe im Modul dokumentierte Blob wurde nicht gefetcht oder verifiziert.</p>
</div></section>

<section><h2>9. English documentation (mathematically equivalent)</h2><div class="panel">
<h3>Statement and role</h3><p>For real \(M,C,R,\beta,\varepsilon\), assume \(C&gt;0\), \(\beta&gt;0\), \(\varepsilon&gt;0\), \(R\ge\log(C/\varepsilon)/(2\beta)\), and \(|M|\le C e^{-2\beta R}\). Then \(|M|\le\varepsilon\). The theorem answers when an exponentially dominated quantity is guaranteed to fall below a prescribed error bound. The dominant bound <code>hbound</code> is an assumption, not something derived on this page. This is an elementary analytic lemma, not a proof of RH, a physical selection principle, or an empirical result.</p>
<h3>Complete derivation</h3><ol><li>Since \(2\beta&gt;0\), <code>div_le_iff₀</code> turns hR into \(\log(C/\varepsilon)\le2\beta R\); <code>mul_comm</code> handles the product order (<code>hkey</code>).</li><li>Positivity of \(C/\varepsilon\) permits <code>Real.exp_log</code>. Monotonicity <code>Real.exp_le_exp.mpr</code> gives \(C/\varepsilon\le e^{2\beta R}\) (<code>h2</code>).</li><li><code>Real.exp_neg</code> and <code>one_div</code> rewrite the negative exponential. With positive denominators, <code>one_div_le_one_div</code> yields \(e^{-2\beta R}\le\varepsilon/C\); <code>field_simp</code> proves \(\varepsilon/C=1/(C/\varepsilon)\) (<code>h3</code>).</li><li>The first <code>calc</code> step is hbound. The second multiplies h3 by the nonnegative \(C\) using <code>mul_le_mul_of_nonneg_left h3 hC.le</code>.</li><li><code>field_simp</code> proves \(C(\varepsilon/C)=\varepsilon\), and transitivity gives \(|M|\le\varepsilon\).</li></ol>
<h3>Interactive laboratory and player</h3><p>The independent numeric inputs vary \(C,\beta,\varepsilon,R,M\), including invalid values. The synchronized R slider, SVG curve, threshold line, epsilon line, current point, hypothesis badges, and residuals all recompute from the same inputs. Presets cover an ordinary valid case, a second valid case, equality at the threshold, a negative threshold, an inapplicable below-threshold case, and β=0. A below-threshold failure is explicitly not a counterexample. Comparisons display a \(10^{-12}\) floating-point tolerance; numerical agreement is not a new formal proof.</p>
<p>The five-step player provides previous/next, direct step selection, automatic play, pause, restart, speed, timeline, fullscreen, keyboard arrows/space, and touch-operable buttons. It synchronizes the current formula, explanation, operation, live parameter status, SVG emphasis, and exact Lean excerpt. These are didactic steps over lines 37–50, not fabricated Lean InfoTree intermediate goals.</p>
<h3>Examples, limits, and formal evidence</h3><p>Fixed numerical fixtures check \(R_*=2.0794415416798357\) and \(B=0.2449128565059638\) for \((C,\beta,\varepsilon,R,M)=(2,.5,.25,2.1,.24)\), plus a second valid case, a negative threshold, and an inapplicable case. A separate 60-digit mpmath calculation examines equality at \(R_*=\log 8\); its tiny residual is identified as finite-precision rounding. No counterexample to the theorem under all hypotheses is claimed.</p>
<p>The separate trustLevel-0 pin has 28 typeDeps and 236 proofDeps and exactly <code>Classical.choice</code>, <code>Quot.sound</code>, and <code>propext</code>. It is deep-equal in two existing EndpointBounds raw exports. This is an extracted existing record, not a new kernel replay; original report target pins refer to <code>endpoint_C_positive</code>. Lean 4.35.0-rc4 and Mathlib revision <code>@@MATHLIB@@</code> are recorded above. No Nanoda replay, whole-repository build, external third-party review, RH progress, derivation of hbound, or public verification is claimed before the separate publication check.</p>
</div></section>
</main><script>
(function(){
'use strict';
var parameterIds=['exp-c','exp-beta','exp-eps','exp-r','exp-m'];
var presets={
 standard:{v:[2,.5,.25,2.1,.24]},
 second:{v:[1,1,.5,.35,.49]},
 threshold:{v:[2,.5,.25,null,.25],threshold:true},
 negative:{v:[.5,2,1,0,.5]},
 below:{v:[2,.5,.25,1,.7]},
 invalid:{v:[2,0,.25,2.1,.24]}
};
var stepNotes=['Schwelle und hR','Exponentialkurve und h2','ε-Linie und Kehrwert h3','aktueller Punkt und hbound','Schlussbadge und Residuum'];
var currentStep=0,timer=null;
function el(id){return document.getElementById(id);}
function num(id){return Number(el(id).value);}
function finite(x){return typeof x==='number'&&Number.isFinite(x);}
function fmt(x){if(!finite(x))return String(x);if(x===0)return '0';var a=Math.abs(x);if(a>=1e7||a<1e-5)return x.toExponential(10);return x.toFixed(12).replace(/0+$/,'').replace(/\.$/,'');}
function status(id,ok,yes,no){var node=el(id);node.textContent=ok?yes:no;node.classList.toggle('ok',ok);node.classList.toggle('bad',!ok);}
function close(a,b){var tolerance=1e-12*Math.max(1,Math.abs(a),Math.abs(b));return Math.abs(a-b)<=tolerance;}
function setLine(id,x1,y1,x2,y2){var n=el(id);n.setAttribute('x1',x1);n.setAttribute('y1',y1);n.setAttribute('x2',x2);n.setAttribute('y2',y2);}
function updatePlot(c,beta,eps,r,bound,threshold,validMath){
 var svg=el('exp-plot'),curve=el('exp-curve'),point=el('exp-current-point');
 if(!validMath||!finite(bound)||!finite(threshold)){curve.setAttribute('d','');point.setAttribute('r','0');el('exp-plot-label').textContent='Keine endliche reelle Kurve für diese Eingaben; Theorem nicht anwendbar.';return;}
 var lo=Math.min(-1,r,threshold-1),hi=Math.max(5,r,threshold+1);if(hi-lo<2){hi=lo+2;}
 var values=[],i,rr,bb;for(i=0;i<=80;i++){rr=lo+(hi-lo)*i/80;bb=c*Math.exp(-(2*beta*rr));if(finite(bb))values.push(bb);}
 values.push(eps,bound);var ymin=Math.min.apply(null,values.concat([0]));var ymax=Math.max.apply(null,values.concat([eps,bound,1e-12]));if(ymax===ymin)ymax=ymin+1;
 function x(v){return 65+(v-lo)/(hi-lo)*670;}function y(v){return 255-(v-ymin)/(ymax-ymin)*220;}
 var d='';for(i=0;i<=80;i++){rr=lo+(hi-lo)*i/80;bb=c*Math.exp(-(2*beta*rr));if(!finite(bb))continue;d+=(d?' L':'M')+x(rr).toFixed(2)+' '+y(bb).toFixed(2);}curve.setAttribute('d',d);
 setLine('exp-threshold-line',x(threshold),35,x(threshold),255);setLine('exp-eps-line',65,y(eps),735,y(eps));
 point.setAttribute('cx',x(r));point.setAttribute('cy',y(bound));point.setAttribute('r','7');
 el('exp-plot-label').textContent='R∈['+fmt(lo)+','+fmt(hi)+'] · B∈['+fmt(ymin)+','+fmt(ymax)+'] · vertikale Schwelle R_*='+fmt(threshold)+' · horizontal ε='+fmt(eps)+' · Achsen dynamisch skaliert, Werte numerisch gerundet';
}
function update(){
 var c=num('exp-c'),beta=num('exp-beta'),eps=num('exp-eps'),r=num('exp-r'),m=num('exp-m');
 var rSlider=el('exp-r-slider');
 if(finite(r)){rSlider.disabled=false;rSlider.min=String(Math.min(-2,r));rSlider.max=String(Math.max(6,r));rSlider.value=String(r);}
 else{rSlider.disabled=true;rSlider.value='0';}
 var positive=c>0&&beta>0&&eps>0,threshold=NaN,bound=NaN,ratio=NaN,posExp=NaN,epsc=NaN;
 if(c>0&&eps>0&&beta!==0){ratio=c/eps;threshold=Math.log(ratio)/(2*beta);}
 if(beta!==0&&finite(r)){posExp=Math.exp(2*beta*r);}
 if(c!==0){epsc=eps/c;}
 if(c>0&&beta!==0&&finite(r)){bound=c*Math.exp(-(2*beta*r));}
 var absm=Math.abs(m),validMath=positive&&finite(threshold)&&finite(bound)&&finite(ratio)&&finite(posExp)&&finite(epsc);
 var hc=c>0,hbeta=beta>0,heps=eps>0;
 var hr=validMath&&(r>=threshold||close(r,threshold));
 var hbound=validMath&&finite(absm)&&(absm<=bound||close(absm,bound));
 var applicable=validMath&&hc&&hbeta&&heps&&hr&&hbound;
 var conclusion=finite(absm)&&finite(eps)&&(absm<=eps||close(absm,eps));
 status('exp-hc',hc,'numerisch erfüllt','verletzt');status('exp-hbeta',hbeta,'numerisch erfüllt','verletzt');status('exp-heps',heps,'numerisch erfüllt','verletzt');
 status('exp-hr',hr,'numerisch erfüllt','verletzt / nicht definiert');status('exp-hbound',hbound,'numerisch erfüllt','verletzt / nicht definiert');
 status('exp-applicability',applicable,'Alle Hypothesen numerisch erfüllt – Theorem anwendbar','Mindestens eine Hypothese verletzt – Theorem nicht anwendbar');
 if(applicable&&conclusion){status('exp-conclusion',true,'|M|≤ε numerisch bestätigt (kein neuer Formalbeweis)','');}
 else if(applicable){status('exp-conclusion',false,'','Numerischer Grenzfall – exakte Prüfung erforderlich');}
 else{status('exp-conclusion',false,'','Keine Theorem-Konklusion anwendbar');}
 el('exp-threshold').textContent='R_* = '+fmt(threshold);el('exp-two-beta-r').textContent=fmt(2*beta*r);el('exp-ratio').textContent=fmt(ratio);el('exp-positive').textContent=fmt(posExp);
 el('exp-bound').textContent='B = '+fmt(bound);el('exp-eps-c').textContent=fmt(epsc);el('exp-r-residual').textContent=fmt(r-threshold);el('exp-bound-residual').textContent=fmt(bound-eps);el('exp-m-residual').textContent=fmt(absm-eps);
 var lines=['Eingaben: C='+fmt(c)+', β='+fmt(beta)+', ε='+fmt(eps)+', R='+fmt(r)+', M='+fmt(m),'R_*=log(C/ε)/(2β)='+fmt(threshold),'2βR='+fmt(2*beta*r),'C/ε='+fmt(ratio),'exp(2βR)='+fmt(posExp),'B=C·exp(−2βR)='+fmt(bound),'ε/C='+fmt(epsc),'|M|='+fmt(absm),'Residuen: R−R_*='+fmt(r-threshold)+' · B−ε='+fmt(bound-eps)+' · |M|−ε='+fmt(absm-eps),'hC='+hc+' · hβ='+hbeta+' · hε='+heps+' · hR='+hr+' · hbound='+hbound,'Theorem numerisch anwendbar='+applicable+' · Konklusion numerisch='+conclusion,'Vergleichstoleranz: 1e-12·max(1,|a|,|b|); nur Gleitkomma-Anzeige, kein Beweisersatz.'];
 if(!validMath)lines.push('Warnung: Logarithmus/Exponentialausdruck oder positive Voraussetzung nicht endlich definiert; keine Kurve und keine Theoremanwendung.');
 if(!applicable)lines.push('Kein Gegenbeispiel: Bei verletzten Voraussetzungen ist das Theorem nicht anwendbar.');
 el('exp-calc').textContent=lines.join(String.fromCharCode(10));updatePlot(c,beta,eps,r,bound,threshold,validMath);renderStep(currentStep);
}
function renderStep(index){
 currentStep=Math.max(0,Math.min(4,index));var steps=document.querySelectorAll('.exp-step');steps.forEach(function(step,i){step.classList.toggle('active',i===currentStep);});
 el('exp-timeline').value=String(currentStep);el('exp-step-count').textContent='Schritt '+(currentStep+1)+'/5';
 document.querySelectorAll('[data-exp-step]').forEach(function(button){button.setAttribute('aria-pressed',Number(button.getAttribute('data-exp-step'))===currentStep?'true':'false');});
 var active=steps[currentStep];el('step-formula').textContent=active.getAttribute('data-formula');el('lab-step-note').textContent=stepNotes[currentStep];el('lab-panel').setAttribute('data-active-step',String(currentStep));
 el('exp-threshold-line').setAttribute('stroke-width',currentStep===0?'6':'2');el('exp-curve').setAttribute('stroke-width',currentStep===1?'6':'3');el('exp-eps-line').setAttribute('stroke-width',currentStep===2?'6':'2');var hasCurve=(el('exp-curve').getAttribute('d')||'').length>0;el('exp-current-point').setAttribute('r',!hasCurve?'0':currentStep===3?'11':'7');
}
function stop(){if(timer){clearInterval(timer);timer=null;}el('exp-play').textContent='Automatisch ▶';}
function go(index){stop();renderStep(index);}
function play(){if(timer){stop();return;}el('exp-play').textContent='Pause ⏸';timer=setInterval(function(){if(currentStep>=4){stop();return;}renderStep(currentStep+1);},Number(el('exp-speed').value));}
parameterIds.forEach(function(id){el(id).addEventListener('input',update);});
el('exp-r-slider').addEventListener('input',function(){el('exp-r').value=el('exp-r-slider').value;update();});
document.querySelectorAll('[data-exp-preset]').forEach(function(button){button.addEventListener('click',function(){var p=presets[button.getAttribute('data-exp-preset')],values=p.v.slice();if(p.threshold)values[3]=Math.log(values[0]/values[2])/(2*values[1]);parameterIds.forEach(function(id,i){el(id).value=String(values[i]);});update();});});
el('exp-prev').onclick=function(){go(currentStep-1);};el('exp-next').onclick=function(){go(currentStep+1);};el('exp-restart').onclick=function(){go(0);};el('exp-play').onclick=play;el('exp-pause').onclick=stop;
el('exp-timeline').oninput=function(){go(Number(el('exp-timeline').value));};document.querySelectorAll('[data-exp-step]').forEach(function(button){button.onclick=function(){go(Number(button.getAttribute('data-exp-step')));};});
el('exp-fullscreen').onclick=async function(){var root=el('proof-player');if(document.fullscreenElement){await document.exitFullscreen();}else if(root.requestFullscreen){await root.requestFullscreen();}};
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
