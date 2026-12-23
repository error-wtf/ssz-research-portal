#!/usr/bin/env python3
"""Build and independently validate the individual endpoint_C_positive page."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import html
import json
import os
from pathlib import Path
from portal_shell import migrate_html
import re

ROOT = Path(__file__).resolve().parent.parent
REPO = Path(os.environ.get("BEWEISE_REPO", str(ROOT.parent / "beweise-repo")))
SOURCE_REL = "eigen/riemann/lean-bridge/EndpointBounds.lean"
SOURCE_SHA = "132b188d2643eacb21e025ed2cb0b453256f4257fc6483398126cf0e4c33a430"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
PIN = ROOT / "data/proof-atlas/kernel-exports/endpoint_c_positive.jsonl"
PIN_SHA = "619c4f1e12e7bba1ef4a0ad9d6667e16d87d761931faa958f042192405cf01a9"
OUT = ROOT / "proofs/rh-endpoint-c-positive.html"
EV = "data/proof-atlas/evidence/endpoint_c_positive_132b188d_0bf3722"
RECEIPT_SHA = "196cd0c69e4cc04cc568bf4bb6d57d335dc53aef86f1d5f4027802b46e0d6183"
HISTORY_SHA = "20e136ce4c633478ce366a30e87b421e58d3dd333acc699fcfb35c6d2d437e83"
BLOCK_SHA = "690cd8c09ecbad7320ff2d6eb9709f3ada23e935b3b2b829c0d1b8aed627f727"
CONTROLS_SHA = "499cc0d03f6df72520b1147c0655cbd3c5fcf7196949b4dbd30b1b8aeb5a3e61"
TARGET_REPORT_SHA = "5bebb0d6a963ca127203ea94bd467936789973eb16d53f1efd3538a1e5cceeaa"
INPUTS_SHA = "a2545b856d9b2900666a9995f12e5dec7ea2a58da7058f9ecda14418c6c92f06"
CONTROL_INPUTS_SHA = "4aa6e9374c1e9b7cfbd0879989023a98ddfe883c206538e98c5a1f3657fa6c23"
CONTROLS_SOURCE_SHA = "d90b49b7aca87b4f4e4175a4a2a9f5195f1e0c601f8354ab91afc5bcf607eaeb"
TARGET_SCRIPT_SHA = "27b761c20bb566b5bebf55e87bf43dcad02b4c279cf3a28a5e68872f3abd4a23"
CONTROL_SCRIPT_SHA = "21a21a8eb838eb326c25b1b043dd06794e47d83646be7ff0bca727d27872fe26"
RAW_SHA = "6b66f1d2f5102fe7bc46d030525f400b665b30e22a49dd850cf97fc81f481269"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    ev = ROOT / EV
    nc = ev / "negative-controls"
    source_path = REPO / SOURCE_REL
    source_bytes = source_path.read_bytes()
    source = source_bytes.decode("utf-8")
    assert len(source_bytes) == 2413 and sha(source_path) == SOURCE_SHA
    target_bytes = b"".join(source_bytes.splitlines(keepends=True)[17:30])
    assert len(target_bytes) == 688 and hashlib.sha256(target_bytes).hexdigest() == BLOCK_SHA
    assert sha(PIN) == PIN_SHA
    assert sha(ev / "reproduction-inputs.json") == INPUTS_SHA
    assert sha(ev / "receipt.json") == RECEIPT_SHA
    assert sha(ev / "history-verification.json") == HISTORY_SHA
    assert sha(ROOT / "scripts/reproduce_endpoint_c_positive_unit.py") == TARGET_SCRIPT_SHA
    assert sha(ROOT / "scripts/reproduce_endpoint_c_positive_negative_controls.py") == CONTROL_SCRIPT_SHA
    assert sha(nc / "reproduction-inputs.json") == CONTROL_INPUTS_SHA
    assert sha(nc / "NegativeControls.lean") == CONTROLS_SOURCE_SHA

    inputs = json.loads((ev / "reproduction-inputs.json").read_text(encoding="utf-8"))
    records = [json.loads(line) for line in PIN.read_text(encoding="utf-8").splitlines()
               if line.startswith("{")]
    assert len(records) == 1
    rec = records[0]
    assert rec["name"] == "endpoint_C_positive" and rec["module"] == "EndpointBounds"
    assert rec["kind"] == "theorem" and not rec["isPrivate"] and not rec["isInternal"]
    assert rec["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert rec["elaboratedType"] == inputs["acceptance"]["elaboratedTypeExact"]
    assert len(rec["typeDeps"]) == 32 and len(rec["proofDeps"]) == 233
    assert inputs["acceptance"]["expectedTypeDepCount"] == 32
    assert inputs["acceptance"]["expectedProofDepCount"] == 233
    assert all(dep in rec["proofDeps"] for dep in inputs["acceptance"]["requireProofDeps"])
    assert all(dep not in rec["proofDeps"] for dep in inputs["acceptance"]["forbidProofDeps"])
    assert inputs["officialStatus"] == "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2"

    runs = [json.loads((ev / f"run{i}/reproduction.json").read_text(encoding="utf-8"))
            for i in (1, 2)]
    assert runs[0] == runs[1]
    assert sha(ev / "run1/reproduction.json") == TARGET_REPORT_SHA
    for run in runs:
        assert run["ok"] and run["recordEqualsPin"] and run["noSorryAx"]
        assert run["targetRecord"] == rec and run["recordCount"] == 2
        assert run["exitCodes"] == {"compile": 0, "kernelExport": 0, "axiomProbe": 0}
        assert run["stepExitCodes"] == {"targetCompile": 0, "kernelExport": 0, "axiomProbe": 0}
        assert run["axiomProbe"]["coveredCount"] == 2
        assert run["axiomProbe"]["theoremLemmaCount"] == 2
        assert run["axiomProbe"]["targetFirst"] and run["axiomProbe"]["noSorryAx"]
    for name in ("AxiomProbe.lean", "compile.log", "kernel-export.raw.log",
                 "axiom-probe.log", "target.jsonl", "reproduction.json"):
        assert (ev / "run1" / name).read_bytes() == (ev / "run2" / name).read_bytes(), name
    assert runs[0]["artifactSha256"] == runs[1]["artifactSha256"]
    assert runs[0]["artifactSha256"]["targetOlean"] == runs[1]["artifactSha256"]["targetOlean"]
    raw = (ev / "run1/kernel-export.raw.log").read_bytes()
    lines = raw.decode("utf-8").splitlines()
    assert len(raw) == 14261 and sha(ev / "run1/kernel-export.raw.log") == RAW_SHA
    assert lines[0] == "KERNEL_EXPORT_BEGIN" and lines[-1] == "KERNEL_EXPORT_END 2"
    raw_records = [json.loads(line) for line in lines if line.startswith("{")]
    assert len(raw_records) == 2
    assert [r for r in raw_records if r.get("name") == "endpoint_C_positive"] == [rec]
    assert raw == (ev / "run2/kernel-export.raw.log").read_bytes()
    assert raw == (ev / "preliminary-pin-creation/kernel-export.raw.log").read_bytes()
    assert raw == (ev / "preliminary-type-mismatch/kernel-export.raw.log").read_bytes()
    assert inputs["fixedExpectationBasis"]["sha256"] == RAW_SHA
    assert (ev / "run1/compile.log").read_text().rstrip().endswith("ENDE 0")
    probe = (ev / "run1/axiom-probe.log").read_text()
    assert len([line for line in probe.splitlines() if "depends on axioms" in line]) == 2
    assert "endpoint_C_positive" in probe.splitlines()[0] and "sorryAx" not in probe

    controls = [json.loads((nc / f"run{i}/reproduction.json").read_text(encoding="utf-8"))
                for i in (1, 2)]
    assert controls[0] == controls[1]
    assert sha(nc / "run1/reproduction.json") == CONTROLS_SHA
    control_inputs = json.loads((nc / "reproduction-inputs.json").read_text(encoding="utf-8"))
    for run in controls:
        assert run["ok"] and run["noSorryAx"] and len(run["examples"]) == 15
        assert len(set(run["examples"])) == 15
        assert run["examples"] == control_inputs["controls"]["expectedExamples"]
        assert run["exitCodes"] == {"compile": 0, "axiomProbe": 0}
        assert run["axiomProbe"]["coveredCount"] == 15 and run["axiomProbe"]["noSorryAx"]
        assert set(run["axiomProbe"]["allowedAxioms"]) == {"Classical.choice", "Quot.sound", "propext"}
    for name in ("AxiomProbe.lean", "compile.log", "axiom-probe.log", "reproduction.json"):
        assert (nc / "run1" / name).read_bytes() == (nc / "run2" / name).read_bytes(), name
    assert controls[0]["artifactSha256"]["controlsOlean"] == controls[1]["artifactSha256"]["controlsOlean"]
    controls_source = (nc / "NegativeControls.lean").read_text(encoding="utf-8")
    assert "import Mathlib" in controls_source and "import EndpointBounds" not in controls_source
    for forbidden in ("endpoint_C_positive", "exp_bound_small", "Real.exp", "Real.log"):
        assert forbidden not in controls_source
    assert not re.search(r"/[h]ome/|/[r]oot/|/[t]mp/",
                         (nc / "preliminary-noncomputable-failure.log").read_text())

    history = json.loads((ev / "history-verification.json").read_text(encoding="utf-8"))
    assert history["declaration"] == "endpoint_C_positive" and history["head"] == COMMIT
    assert history["allTargetBlocksByteIdentical"] and history["allSnapshotSourceFilesByteIdentical"]
    assert history["exactTargetPathStatesByteIdentical"]
    assert history["exactTargetPathIntroducingCommitCount"] == 1
    assert len(history["results"]) == 3 and len(history["snapshots"]) == 3
    assert [item["pathRelation"] for item in history["results"]] == [
        "earlier_byte_identical_blob_at_different_path", "exact_target_path_introduced",
        "exact_target_path_head"]
    for item in history["results"]:
        assert item["targetBlockBytes"] == 688 and item["targetBlockSha256"] == BLOCK_SHA
        assert item["sourceBytes"] == 2413 and item["sourceSha256"] == SOURCE_SHA
        assert item["targetBlockByteIdenticalTo44bb88e"] and item["sourceFileByteIdenticalTo44bb88e"]
    for snap in history["snapshots"]:
        path = ROOT / snap["path"]
        data = path.read_bytes()
        assert sha(path) == snap["sha256"] and len(data) == snap["bytes"] == 2413
        block = b"".join(data.splitlines(keepends=True)[17:30])
        assert len(block) == snap["blockBytes"] == 688
        assert hashlib.sha256(block).hexdigest() == snap["blockSha256"] == BLOCK_SHA
    duplicates = history["duplicatesAtHead"]
    assert len(duplicates) == 4 and all(item["byteIdenticalToTarget"] for item in duplicates)
    assert [item["trackedAtHead"] for item in duplicates] == [True, True, True, False]

    receipt = json.loads((ev / "receipt.json").read_text(encoding="utf-8"))
    assert receipt["unit"] == "endpoint_c_positive-1552b4abf4"
    assert receipt["kernelExport"]["pinSha256"] == PIN_SHA
    assert receipt["reproduction"]["reportSha256"] == TARGET_REPORT_SHA
    assert receipt["negativeControls"]["reportSha256"] == CONTROLS_SHA
    assert receipt["historyVerification"]["sha256"] == HISTORY_SHA
    for item in receipt["artifactIndex"]:
        path = ROOT / item["path"]
        assert path.is_file() and sha(path) == item["sha256"] and path.stat().st_size == item["bytes"], item["path"]

    # Independent exact rational arithmetic for every interactive preset.
    def div(a: Fraction, b: Fraction) -> Fraction:
        return Fraction(0) if b == 0 else a / b

    def calculate(m: Fraction, beta: Fraction, alpha: Fraction, p0: Fraction):
        d = m - beta
        t1 = div(Fraction(1), d * d)
        bracket = 1 + div(m, d) + div(abs(alpha), d)
        t2 = div(Fraction(1), p0) * bracket * bracket
        return d, t1, bracket, t2, t1 + t2

    F = Fraction
    cases = {
        "basic": ((F(1), F(1, 2), F(0), F(1)), (F(1, 2), F(4), F(3), F(9), F(13))),
        "absneg": ((F(1), F(1, 2), F(-7), F(1)), (F(1, 2), F(4), F(17), F(289), F(293))),
        "abspos": ((F(1), F(1, 2), F(7), F(1)), (F(1, 2), F(4), F(17), F(289), F(293))),
        "docscale": ((F(3, 5), F(1, 2), F(3), F(1, 4)), (F(1, 10), F(100), F(37), F(5476), F(5576))),
        "gap": ((F(1), F(999, 1000), F(0), F(1)), (F(1, 1000), F(1000000), F(1001), F(1002001), F(2002001))),
        "weaker": ((F(-1), F(-2), F(5), F(1)), (F(1), F(1), F(5), F(25), F(26))),
        "p0neg": ((F(2), F(1), F(0), F(-1)), (F(1), F(1), F(3), F(-9), F(-8))),
        "betanonpos": ((F(-1), F(-2), F(0), F(1)), (F(1), F(1), F(0), F(0), F(1))),
        "p0zero": ((F(2), F(1), F(0), F(0)), (F(1), F(1), F(3), F(0), F(1))),
        "meq": ((F(1), F(1), F(7), F(1)), (F(0), F(0), F(1), F(1), F(1))),
    }
    for name, (args, expected) in cases.items():
        got = calculate(*args)
        assert got == expected, (name, got, expected)
    for name in ("basic", "absneg", "abspos", "docscale", "gap"):
        m, beta, alpha, p0 = cases[name][0]
        d, t1, bracket, t2, total = calculate(m, beta, alpha, p0)
        assert m > beta > 0 and p0 > 0 and t1 > 0 and t2 > 0 and total > 0
        assert bracket > 1 and t1 + div(Fraction(1), p0) < total
    assert calculate(F(1), F(1, 2), F(-7), F(1)) == calculate(F(1), F(1, 2), F(7), F(1))
    assert cases["p0neg"][1][-1] < 0
    assert cases["betanonpos"][1][2] == 0 and cases["betanonpos"][1][-1] == 1
    assert cases["p0zero"][1][-1] == 1 and cases["meq"][1][-1] == 1

    type_deps = "".join(f"<li><code>{html.escape(dep)}</code></li>" for dep in rec["typeDeps"])
    proof_deps = "".join(f"<li><code>{html.escape(dep)}</code></li>" for dep in rec["proofDeps"])
    replacements = {
        "@@SOURCE_SHA@@": SOURCE_SHA, "@@SOURCE_REL@@": SOURCE_REL, "@@COMMIT@@": COMMIT,
        "@@EV@@": EV, "@@ELABORATED@@": html.escape(rec["elaboratedType"]),
        "@@TYPE_DEPS@@": type_deps, "@@PROOF_DEPS@@": proof_deps,
        "@@TYPE_COUNT@@": "32", "@@PROOF_COUNT@@": "233",
        "@@SOURCE_BYTES@@": str(len(source_bytes)), "@@SOURCE_HTML@@": html.escape(source),
        "@@PIN_SHA@@": PIN_SHA, "@@RECEIPT_SHA@@": RECEIPT_SHA, "@@HISTORY_SHA@@": HISTORY_SHA,
        "@@BLOCK_SHA@@": BLOCK_SHA, "@@CONTROLS_SHA@@": CONTROLS_SHA,
        "@@TARGET_REPORT_SHA@@": TARGET_REPORT_SHA, "@@INPUTS_SHA@@": INPUTS_SHA,
    }
    page = r"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico"><title>endpoint_C_positive – Positivität der Endpoint-Abschätzungskonstanten</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<nav class="small"><a href="../proofs.html">← Proofs-Bibliothek</a> · <a href="../proof-atlas.html#id=endpoint_c_positive-1552b4abf4">Proof Atlas: endpoint_C_positive</a> · <a href="../index.html">Portal-Übersicht</a> · <a href="../proof-atlas.html#id=exp_bound_small-0fd7029226">Schwester theorem exp_bound_small (separat)</a></nav>
<header id="theorem-detail"><span class="badge">KERNEL_AUDITED · NUR DIESE DEKLARATION</span>
<h1><code>endpoint_C_positive</code></h1>
<p class="muted">Individuelle deutsche und englische Beweisseite · beweise@<code>0bf3722</code> · eigen/riemann/lean-bridge/EndpointBounds.lean:18–30<br>
Quell-SHA-256: <code>@@SOURCE_SHA@@</code> · permanente Ziel-URL: <code>https://error-wtf.github.io/ssz-research-portal/proofs/rh-endpoint-c-positive.html</code></p>
<p><a href="https://github.com/error-wtf/beweise/blob/@@COMMIT@@/@@SOURCE_REL@@#L18-L30">Original-Lean-Quelle</a> · <a href="../data/proof-atlas/kernel-exports/endpoint_c_positive.jsonl">Kernel-Pin</a> · <a href="../@@EV@@/receipt.json">Prüf-Receipt</a> · <a href="../@@EV@@/run1/reproduction.json">Lauf 1</a> · <a href="../@@EV@@/run2/reproduction.json">Lauf 2</a> · <a href="../@@EV@@/history-verification.json">Historienvergleich</a></p></header>

<section class="panel"><h2>1. Exakte Aussage, Motivation und Voraussetzungen</h2>
<p>Für reelle Parameter \(m,\beta,\alpha,p_0\) mit \(m&gt;\beta&gt;0\) und \(p_0&gt;0\) definiert die Quelle die Abschätzungskonstante</p>
<p class="formula">C = 1/(m−β)² + (1/p₀)·(1 + m/(m−β) + |α|/(m−β))² &gt; 0.</p>
<pre>theorem endpoint_C_positive (m β α p₀ : ℝ) (hm : m &gt; β) (hβ : β &gt; 0) (hp₀ : p₀ &gt; 0) :
    0 &lt; 1 / (m - β) ^ 2 + 1 / p₀ * (1 + m / (m - β) + |α| / (m - β)) ^ 2 := by
  have h1 : (0:ℝ) &lt; m - β := by linarith
  have h2 : (0:ℝ) &lt; 1 / (m - β) ^ 2 :=
    div_pos one_pos (pow_pos (sub_pos.mpr hm) 2)
  have hpos : (0:ℝ) &lt; 1 + m / (m - β) + |α| / (m - β) := by
    have hq : (0:ℝ) &lt; m / (m - β) := div_pos (by linarith) h1
    have hq2 : (0:ℝ) ≤ |α| / (m - β) :=
      div_nonneg (abs_nonneg α) h1.le
    linarith
  have h3 : (0:ℝ) &lt; 1 / p₀ * (1 + m / (m - β) + |α| / (m - β)) ^ 2 :=
    mul_pos (div_pos one_pos hp₀) (pow_pos hpos 2)
  linarith</pre>
<p><strong>Motivation im Quellkontext:</strong> Der Modulheader verwendet C in einer exponentiellen Endpoint-Schranke der Form \(|M_+(R)|\le C e^{-2\beta R}\). Die hier bewiesene Positivität macht die Konstante als positive Schranke brauchbar. Der Header nennt außerdem \(m=8-B_{DR}\) und \(p_0=\inf P\); diese Zertifikatsherleitung und die weitere RH-Kette sind <strong>nicht</strong> Gegenstand dieses Beweises und wurden nicht unabhängig verifiziert.</p>
<ul class="checklist"><li><code>hm : m &gt; β</code> liefert \(d=m−β&gt;0\).</li>
<li><code>hβ : β &gt; 0</code> liefert zusammen mit hm \(m&gt;0\), benötigt für \(m/d&gt;0\) im ursprünglichen Beweisweg.</li>
<li><code>hp₀ : p₀ &gt; 0</code> liefert \(1/p_0&gt;0\).</li>
<li><code>α : ℝ</code> ist beliebig; nur \(|α|\ge0\) geht in die Formel ein.</li></ul>
<p>Die Konstante ist endlich, solange \(d\ne0\) und \(p_0\ne0\). Die positiven Hypothesen schließen beide Nullnenner aus. Die Aussage beweist weder \(exp_bound_small\) noch die Riemannsche Vermutung.</p>
<h3>Elaborierter Kernel-Typ (trustLevel 0, Normalform)</h3><pre>@@ELABORATED@@</pre></section>

<section id="visualization"><h2>2. Interaktive Berechnung: m, β, α und p₀ verändern</h2><div class="panel">
<p>Alle Regler sind frei veränderbar – auch außerhalb der Theorem-Hypothesen. Die Anzeige trennt deshalb drei Fragen: <strong>sind die Originalvoraussetzungen erfüllt?</strong>, <strong>ist der Ausdruck mathematisch definiert?</strong> und <strong>welchen Wert liefert Leans totalisierte Division?</strong> Bei gültigen Parametern stimmen mathematischer und Lean-Wert überein.</p>
<div class="controls"><label>m <input id="m" type="range" min="-2" max="8" step="0.001" value="1"> <output id="m-value">1</output></label>
<label>β <input id="beta" type="range" min="-2" max="2" step="0.001" value="0.5"> <output id="beta-value">0.5</output></label></div>
<div class="controls"><label>α <input id="alpha" type="range" min="-20" max="20" step="0.1" value="0"> <output id="alpha-value">0</output></label>
<label>p₀ <input id="p0" type="range" min="-2" max="4" step="0.001" value="1"> <output id="p0-value">1</output></label></div>
<div class="controls"><button data-preset="basic">Basis: C=13</button><button data-preset="absneg">α=−7: C=293</button><button data-preset="abspos">α=+7: C=293</button>
<button data-preset="docscale">Doc-Skala: C=5576</button><button data-preset="gap">Gap 0.001: C=2002001</button><button data-preset="weaker">schwacher Fall: C=26</button></div>
<div class="controls"><button data-preset="p0neg">Gegenbeispiel p₀=−1</button><button data-preset="betanonpos">β≤0: B=0</button><button data-preset="p0zero">p₀=0 totalisiert</button><button data-preset="meq">m=β totalisiert</button></div>
<p><span id="valid-status" class="badge">Originalhypothesen: erfüllt</span> <span id="math-status" class="badge">mathematisch definiert: ja</span></p>
<ul class="checklist"><li>hm (m&gt;β): <strong id="hm-status">erfüllt</strong></li><li>hβ (β&gt;0): <strong id="hbeta-status">erfüllt</strong></li><li>hp₀ (p₀&gt;0): <strong id="hp0-status">erfüllt</strong></li></ul>
<div class="grid"><div class="panel"><h3>Summand 1</h3><p class="formula">T₁ = 1/d²</p><p id="term1-value" class="formula">4</p><p class="small">Positiv, wenn d≠0; im Originalbeweis folgt d&gt;0 aus hm.</p></div>
<div class="panel"><h3>Klammerterm</h3><p class="formula">B = 1 + m/d + |α|/d</p><p>m/d = <span id="ratio-m-value">2</span> · |α|/d = <span id="ratio-a-value">0</span></p><p>B = <span id="bracket-value" class="formula">3</span></p></div>
<div class="panel"><h3>Summand 2</h3><p class="formula">T₂ = (1/p₀)·B²</p><p id="term2-value" class="formula">9</p><p class="small">Im Originalbeweis: 1/p₀&gt;0 und B&gt;0, also B²&gt;0.</p></div>
<div class="panel"><h3>Summe und Schluss</h3><p class="formula">C = T₁ + T₂</p><p id="c-value" class="formula">13</p><p id="conclusion" class="formula">C&gt;0: true · Originaltheorem anwendbar: true</p><p id="stronger-status" class="small">Zusatzkontrolle: C&gt;T₁+1/p₀</p></div></div>
<svg viewBox="0 0 560 230" role="img" aria-label="Vorzeichen und relative Groesse beider Summanden">
<rect class="plot-background" x="0" y="0" width="560" height="230"/>
<text x="30" y="28" class="label">Getrennte Summandenbalken um die Nulllinie; Skala dynamisch, Zahlen oben maßgeblich</text>
<line x1="280" y1="45" x2="280" y2="190" stroke="#ffcc66" stroke-width="2"/>
<text x="286" y="55" class="label">0</text><text x="500" y="55" class="label">positiv →</text><text x="30" y="55" class="label">← negativ</text>
<text x="30" y="82" class="label">T₁</text><rect id="term1-bar" x="280" y="66" width="160" height="24" fill="#7ee2a8"/><text id="term1-bar-label" x="300" y="83" class="label on-bar">T₁</text>
<text x="30" y="152" class="label">T₂</text><rect id="term2-bar" x="280" y="136" width="360" height="24" fill="#78dce8"/><text id="term2-bar-label" x="300" y="153" class="label on-bar">T₂</text>
<text id="bar-scale-label" x="30" y="205" class="label">Skala</text></svg>
<pre id="calc" class="viz-output"></pre>
<p class="small">Synchronisation mit dem Proof Player: <span id="step-formula" class="formula">Schritt 1: h1 – d=m−β&gt;0 aus hm</span></p>
</div></section>

<section id="proof-player" class="proof-player"><h2>3. Vollständige Herleitung mit Proof Player (5 Schritte)</h2><div class="panel">
<p class="small muted"><strong>Ehrlichkeitsvermerk:</strong> Die fünf didaktischen Schritte gruppieren genau die Originalzeilen 20–30. Die Live-Status anzeigen, ob die jeweilige Voraussetzung im aktuellen Reglerstand erfüllt ist. Bei verletzten Hypothesen wird der Originalbeweis nicht als anwendbar ausgegeben.</p>
<div class="controls"><button id="prev">◀ Zurück</button><button id="next">Weiter ▶</button><button id="play">Automatisch ▶</button><button id="reset">↺ Neustart</button><button id="fullscreen">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="4" value="0" style="width:100%" aria-label="Beweisschritt">
<article class="step" data-formula="Schritt 1: h1 – d=m−β&gt;0 aus hm"><h3>1. Positive Differenz</h3><p class="formula">d = m−β &gt; 0</p><p><code>have h1 : 0 &lt; m−β := by linarith</code> verwendet hm. Live: <strong id="proof-h1">erfüllt</strong>.</p><pre>have h1 : (0:ℝ) &lt; m - β := by linarith</pre></article>
<article class="step" data-formula="Schritt 2: h2 – erster Summand 1/d²&gt;0"><h3>2. Erster Summand strikt positiv</h3><p class="formula">d&gt;0 ⇒ d²&gt;0 ⇒ 1/d²&gt;0</p><p><code>div_pos one_pos (pow_pos (sub_pos.mpr hm) 2)</code> kombiniert Positivität von 1, des Quadrats und der Division. Live: <strong id="proof-h2">erfüllt</strong>.</p><pre>have h2 : (0:ℝ) &lt; 1 / (m - β) ^ 2 :=
  div_pos one_pos (pow_pos (sub_pos.mpr hm) 2)</pre></article>
<article class="step" data-formula="Schritt 3: hpos – B&gt;0 aus m/d&gt;0 und |α|/d≥0"><h3>3. Klammerterm strikt positiv</h3><p class="formula">m&gt;0, d&gt;0 ⇒ m/d&gt;0; &nbsp; |α|/d≥0 ⇒ B=1+m/d+|α|/d&gt;0</p><p>Hier wird hβ über <code>by linarith</code> für \(m&gt;0\) gebraucht. <code>div_nonneg (abs_nonneg α) h1.le</code> liefert den nichtnegativen α-Anteil. Live hq/hq2/hpos: <strong id="proof-hpos">erfüllt</strong>.</p><pre>have hq : (0:ℝ) &lt; m / (m - β) := div_pos (by linarith) h1
have hq2 : (0:ℝ) ≤ |α| / (m - β) :=
  div_nonneg (abs_nonneg α) h1.le
linarith</pre></article>
<article class="step" data-formula="Schritt 4: h3 – zweiter Summand (1/p₀)·B²&gt;0"><h3>4. Zweiter Summand strikt positiv</h3><p class="formula">p₀&gt;0 ⇒ 1/p₀&gt;0; &nbsp; B&gt;0 ⇒ B²&gt;0; &nbsp; Produkt&gt;0</p><p><code>mul_pos (div_pos one_pos hp₀) (pow_pos hpos 2)</code>. Live: <strong id="proof-h3">erfüllt</strong>.</p><pre>have h3 : (0:ℝ) &lt; 1 / p₀ * (1 + m / (m - β) + |α| / (m - β)) ^ 2 :=
  mul_pos (div_pos one_pos hp₀) (pow_pos hpos 2)</pre></article>
<article class="step" data-formula="Schritt 5: linarith – Summe zweier strikt positiver Summanden ist positiv"><h3>5. Summe schließen</h3><p class="formula">T₁&gt;0 ∧ T₂&gt;0 ⇒ C=T₁+T₂&gt;0</p><p>Die letzte <code>linarith</code> addiert h2 und h3. Es werden keine zusätzlichen Annahmen über α, eine Produktionszelle oder die RH-Kette eingeführt. Live: <strong id="proof-conclusion">erfüllt</strong>.</p><pre>linarith</pre></article>
</div></section>

<section><h2>4. Exakte berechenbare Beispiele</h2><div class="panel">
<table><tr><th>Fall</th><th>m</th><th>β</th><th>α</th><th>p₀</th><th>d</th><th>T₁</th><th>B</th><th>T₂</th><th>C</th><th>Lean-Kontrolle</th></tr>
<tr><td>Basis</td><td>1</td><td>1/2</td><td>0</td><td>1</td><td>1/2</td><td>4</td><td>3</td><td>9</td><td><strong>13</strong></td><td><code>control_example_basic</code></td></tr>
<tr><td>α negativ</td><td>1</td><td>1/2</td><td>−7</td><td>1</td><td>1/2</td><td>4</td><td>17</td><td>289</td><td><strong>293</strong></td><td><code>control_example_abs_neg</code></td></tr>
<tr><td>α positiv</td><td>1</td><td>1/2</td><td>7</td><td>1</td><td>1/2</td><td>4</td><td>17</td><td>289</td><td><strong>293</strong></td><td><code>control_example_abs_pos</code></td></tr>
<tr><td>Doc-Skala</td><td>3/5</td><td>1/2</td><td>3</td><td>1/4</td><td>1/10</td><td>100</td><td>37</td><td>5476</td><td><strong>5576</strong></td><td><code>control_example_doc_scale</code></td></tr>
<tr><td>kleiner Gap</td><td>1</td><td>999/1000</td><td>0</td><td>1</td><td>1/1000</td><td>1000000</td><td>1001</td><td>1002001</td><td><strong>2002001</strong></td><td><code>control_example_gap_blowup</code></td></tr>
<tr><td>p₀ negativ</td><td>2</td><td>1</td><td>0</td><td>−1</td><td>1</td><td>1</td><td>3</td><td>−9</td><td><strong>−8</strong></td><td><code>control_p0_negative_counterexample</code></td></tr>
<tr><td>β≤0</td><td>−1</td><td>−2</td><td>0</td><td>1</td><td>1</td><td>1</td><td>0</td><td>0</td><td><strong>1</strong></td><td><code>control_beta_nonpositive_second_zero</code></td></tr>
<tr><td>schwächerer Fall</td><td>−1</td><td>−2</td><td>5</td><td>1</td><td>1</td><td>1</td><td>5</td><td>25</td><td><strong>26</strong></td><td>Zahlenwert; allgemeiner Schwachsatz separat</td></tr></table>
<p>Bei gültigen Hypothesen gilt zusätzlich die separat formulierte und formal kontrollbewiesene verschärfte Schranke \(C&gt;T_1+1/p_0\), weil \(B&gt;1\) und damit \(B²&gt;1\). Sie ist <strong>nicht</strong> die Originalaussage und ersetzt sie nicht. Für \(d\to0^+\) zeigen die Beispiele den Blow-up; aus einzelnen Zahlen folgt kein universeller Beweis.</p></div></section>

<section><h2>5. Grenzfälle, Gegenbeispiele und Totalisierung</h2><div class="grid">
<div class="panel"><h3>Innerhalb und knapp außerhalb der Hypothesen</h3><ul>
<li><strong>p₀=−1:</strong> m=2, β=1, α=0 ergibt C=1−9=−8. Die Konklusion wird falsch; hp₀ ist für sie essenziell.</li>
<li><strong>β≤0:</strong> m=−1, β=−2, α=0, p₀=1 ergibt B=0, T₂=0 und C=1. Die Konklusion bleibt zufällig wahr, aber „beide Summanden &gt;0“ und der Originalbeweis gelten nicht.</li>
<li><strong>Schwächere Hypothesen:</strong> Die separate Kontrolle <code>control_weaker_hypotheses_conclusion</code> beweist C&gt;0 bereits aus m≠β und p₀&gt;0: T₁&gt;0 und T₂≥0. hβ ist für diese abgeschwächte Konklusion also redundant, nicht für den ursprünglichen Weg über m&gt;0 und B&gt;0.</li>
<li><strong>α-Vorzeichen:</strong> <code>control_abs_sign_invariance</code> beweist C(m,β,−α,p₀)=C(m,β,α,p₀).</li></ul></div>
<div class="panel"><h3>Nullnenner: Mathematik versus Lean</h3><ul>
<li><strong>p₀=0:</strong> mathematisch ist 1/p₀ undefiniert. Lean totalisiert 1/0=0; im Beispiel m=2, β=1, α=0 wird C=1. Das ist ein Totalisierungsartefakt, kein definierter Endpoint-Wert.</li>
<li><strong>m=β:</strong> mathematisch sind 1/d², m/d und |α|/d undefiniert. Lean setzt diese Divisionen auf 0; im Beispiel m=β=1, α=7, p₀=1 wird B=1 und C=1. hm schließt diesen Fall im Theorem aus.</li>
<li>Die Regler zeigen bei Nullnennern daher immer zusätzlich <strong>mathematisch definiert: nein</strong>. Ein endlicher Lean-Wert beweist keine Hypothesenunabhängigkeit.</li>
<li><strong>Grenzwert:</strong> Für feste gültige m,α,p₀ und d→0⁺ wachsen die Terme typischerweise wie d⁻²; der Gap-Preset macht das zahlenmäßig sichtbar, beweist aber keine asymptotische Aussage.</li></ul></div></div>
<p class="small"><strong>Formale Negativ- und Grenzkontrollen:</strong> 15 eigene Lean-Theoreme in <a href="../@@EV@@/negative-controls/NegativeControls.lean">NegativeControls.lean</a> importieren nur Mathlib und verwenden weder <code>endpoint_C_positive</code> noch <code>exp_bound_small</code>, <code>Real.exp</code> oder <code>Real.log</code>. Zwei offizielle Läufe sind byte-identisch, 15/15 ohne <code>sorryAx</code>, Report-SHA-256 <code>@@CONTROLS_SHA@@</code>: <a href="../@@EV@@/negative-controls/run1/reproduction.json">Report</a> und <a href="../@@EV@@/negative-controls/run1/axiom-probe.log">Axiomlog</a>. Der erste <code>noncomputable</code>-Fehllauf bleibt unter <a href="../@@EV@@/negative-controls/preliminary-noncomputable-failure.log">preliminary-noncomputable-failure.log</a> sichtbar; frühe Lauf-Kandidaten vor der Public-Hygiene-Sanitisierung sind separat als <a href="../@@EV@@/negative-controls/superseded-prepublic-hygiene/README.md">superseded</a> markiert.</p></section>

<section><h2>6. Formale Abhängigkeiten, Axiome und Prüfbelege</h2><div class="panel">
<p><strong>Importgraph:</strong> Die eigenständige Datei importiert nur <code>Mathlib</code>; es gibt keine lokale direkte Abhängigkeitsdatei. Der Pin enthält <strong>@@TYPE_COUNT@@ typeDeps</strong> und <strong>@@PROOF_COUNT@@ proofDeps</strong>. Direkt nachweisbar sind unter anderem <code>div_pos</code>, <code>one_pos</code>, <code>pow_pos</code>, <code>sub_pos</code>, <code>Iff.mpr</code>, <code>div_nonneg</code>, <code>abs_nonneg</code>, <code>mul_pos</code> und <code>Mathlib.Tactic.Linarith.lt_irrefl</code>. Die 233 Einträge enthalten zusätzlich Typklassen sowie von <code>linarith</code>/<code>ring</code> erzeugte Komponenten; die hohe-level Liste ist nicht die vollständige Liste.</p>
<p><strong>Nicht direkte proofDeps:</strong> <code>endpoint_C_positive</code> selbst, <code>exp_bound_small</code>, <code>Real.exp</code> und <code>Real.log</code>. Das Schwester theorem wird nicht mitbewiesen.</p>
<details><summary>typeDeps (@@TYPE_COUNT@@ Einträge, vollständig)</summary><ul>@@TYPE_DEPS@@</ul></details>
<details><summary>proofDeps (@@PROOF_COUNT@@ Einträge, vollständig)</summary><ul>@@PROOF_DEPS@@</ul></details>
<table><tr><th>Prüfung</th><th>Evidenz</th></tr>
<tr><td>Frischer Compile</td><td>EndpointBounds mit <code>-DwarningAsError=true</code>, Exit 0, <a href="../@@EV@@/run1/compile.log">compile.log</a> mit <code>ENDE 0</code>; nur dieses Modul, nicht das Gesamt-Repository</td></tr>
<tr><td>Kernel/Typ</td><td><a href="../data/proof-atlas/kernel-exports/endpoint_c_positive.jsonl">Pin</a> SHA-256 <code>@@PIN_SHA@@</code>, trustLevel 0, exakte Normalform, 32/233 Dependencies</td></tr>
<tr><td>Axiome</td><td>Genau <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>; Ziel-voran-Probe 2/2 ohne <code>sorryAx</code></td></tr>
<tr><td>Reproduktion</td><td>Zwei Läufe von <a href="../scripts/reproduce_endpoint_c_positive_unit.py">reproduce_endpoint_c_positive_unit.py</a>: sechs Artefakte byte-identisch, Report <code>@@TARGET_REPORT_SHA@@</code>, Olean-Hashes laut Reports identisch, <code>recordEqualsPin=true</code></td></tr>
<tr><td>Fixed Inputs</td><td><a href="../@@EV@@/reproduction-inputs.json">reproduction-inputs.json</a> SHA-256 <code>@@INPUTS_SHA@@</code>; Preliminary-Pin und Typformat-Fehllauf sind ausdrücklich keine offizielle Evidenz</td></tr>
<tr><td>Kontrollen</td><td>15 unabhängige Lean-Theoreme, zwei byte-identische Läufe, Report <code>@@CONTROLS_SHA@@</code></td></tr>
<tr><td>Review</td><td>Status in der Kuration; <a href="../data/proof-atlas/review/rh-endpoint-c-positive.md">Schema-2-Review</a> und <a href="../data/proof-atlas/review/rh-endpoint-c-positive-principles.csv">achtzeiliges Goldset</a></td></tr></table>
<p><strong>Weitere Belege:</strong> <a href="../@@EV@@/receipt.json">Receipt</a> SHA-256 <code>@@RECEIPT_SHA@@</code> · <a href="../@@EV@@/run1/kernel-export.raw.log">Raw-Export</a> · <a href="../@@EV@@/run1/axiom-probe.log">Axiomprobe</a> · <a href="../@@EV@@/run1/target.jsonl">Zielrecord</a>. <strong>Nicht behauptet:</strong> Nanoda-Replay, externe Drittprüfung, Gesamt-Repository-Build, RH-Vollbeweis oder empirische Bestätigung.</p></div></section>

<section><h2>7. Vollständiger Original-Lean-Code (byte-exakt)</h2><div class="panel">
<p class="small">Gesamte Datei <code>EndpointBounds.lean</code>, @@SOURCE_BYTES@@ Bytes, SHA-256 <code>@@SOURCE_SHA@@</code>, Commit <code>0bf3722</code>. Das Ziel steht in Zeilen 18–30; <code>exp_bound_small</code> beginnt erst in Zeile 34 und ist nicht Teil dieser Kuration.</p>
<details><summary>Gesamte Quelle anzeigen</summary><pre>@@SOURCE_HTML@@</pre></details></div></section>

<section><h2>8. Wissenschaftliche Bedeutung, Gültigkeitsgrenzen und Historie</h2><div class="panel">
<p>Die Positivität von C ist eine konkrete algebraisch-ordnungstheoretische Voraussetzung für die im Modulheader beschriebene exponentielle Endpoint-Abschätzung. Der Beweis zeigt separat, warum jeder der beiden Summanden unter den genannten Hypothesen strikt positiv ist. Er zeigt nicht, dass eine konkrete Produktionszelle m, β und p₀ tatsächlich die benötigten Zertifikate besitzt.</p>
<p><strong>Gültigkeitsgrenzen:</strong> Keine RH-Aussage, keine Herleitung von \(m=8-B_{DR}\) oder \(p_0=\inf P\), kein Beweis von <code>exp_bound_small</code>, keine physikalische oder empirische Interpretation. Totalisierte Nulldivision ist kein mathematischer Grenzwert. Die separat bewiesene schwächere Hypothesenform und die stärkere untere Schranke werden nicht mit dem Originaltheorem verwechselt.</p>
<p><strong>Historie:</strong> Der 688-Byte-Zielblock (SHA-256 <code>@@BLOCK_SHA@@</code>) und die 2.413-Byte-Gesamtdatei sind in drei Snapshots byte-identisch: <code>44bb88e</code> unter <strong>projekte/mathverify/Mathverify/EndpointBounds.lean</strong>, <code>7b90f3a</code> und HEAD unter <strong>eigen/riemann/lean-bridge/EndpointBounds.lean</strong>. Der frühere Pfad wird ausdrücklich nicht als früherer lean-bridge-Pfad ausgegeben; der exakte Zielpfad wurde in 7b90f3a eingeführt. Details: <a href="../@@EV@@/history-verification.json">history-verification.json</a> SHA-256 <code>@@HISTORY_SHA@@</code> und <a href="../@@EV@@/history/README.md">Snapshots</a>.</p>
<p>Vier Arbeitsbaum-Kopien sind separat hashed: drei getrackte Kopien und eine nicht getrackte <code>.audit</code>-Kopie. Ihre eigenen Queue-IDs werden durch diese eine Kuration nicht abgeschlossen. Die Modul-Doku nennt einen externen Blob <code>c8c7c5e…</code>; dieser wurde nicht gefetcht oder als verifiziert ausgegeben. Git-Herkunft und <code>workingTreeClean</code> bleiben Coordinator-Evidenz; keine allgemeine Versionsunabhängigkeit.</p></div></section>

<section><h2>9. English documentation</h2><div class="panel">
<h3>Statement, hypotheses, and motivation</h3><p>For real \(m,\beta,\alpha,p_0\) with \(m&gt;\beta&gt;0\) and \(p_0&gt;0\), the theorem proves
\(C=1/(m−β)^2+(1/p_0)(1+m/(m−β)+|α|/(m−β))^2&gt;0\).
The source uses C in an exponential endpoint bound. This page proves only the positivity declaration, not the derivation of \(m=8-B_{DR}\), \(p_0=\inf P\), the sibling theorem <code>exp_bound_small</code>, or the Riemann Hypothesis.</p>
<h3>Complete derivation</h3><ol>
<li><code>h1</code>: hm gives \(d=m−β&gt;0\) by <code>linarith</code>.</li>
<li><code>h2</code>: <code>div_pos one_pos (pow_pos (sub_pos.mpr hm) 2)</code> gives \(1/d^2&gt;0\).</li>
<li><code>hpos</code>: hβ and hm give \(m&gt;0\), hence \(m/d&gt;0\); <code>div_nonneg (abs_nonneg α) h1.le</code> gives \(|α|/d\ge0\). Therefore \(B=1+m/d+|α|/d&gt;0\).</li>
<li><code>h3</code>: hp₀ gives \(1/p_0&gt;0\), and \(B&gt;0\) gives \(B^2&gt;0\); <code>mul_pos</code> proves the second summand positive.</li>
<li>The final <code>linarith</code> adds the two strictly positive summands.</li></ol>
<h3>Interactive mathematics</h3><p>The four sliders independently vary m, β, α, and p₀, including invalid values. The page computes d, both divisions in B, B itself, \(1/p_0\), both summands, and C. Signed bars visualize the summands; live badges show hm, hβ, hp₀, mathematical definability, and applicability of the original proof. Exact presets give C=13, 293 for α=±7, 5576, and 2002001 for gap 0.001. The α sign is irrelevant because only |α| occurs.</p>
<h3>Counterexamples and totalization</h3><p>At m=2, β=1, α=0, p₀=−1, C=−8, so the conclusion fails. At m=−1, β=−2, α=0, p₀=1, B=0 and the second summand is zero while C=1: the conclusion may remain true outside hβ, but the original “both summands positive” route does not apply. A separate control proves the weaker conclusion from \(m\neβ\) and \(p_0&gt;0\). At p₀=0 or m=β, the mathematical expression is undefined; Lean's totalized division can still return a finite value, which is not a mathematical endpoint value or hypothesis independence.</p>
<h3>Formal evidence and scope</h3><p>The trustLevel-0 record has 32 typeDeps and 233 proofDeps, including tactic- and typeclass-generated components, and exactly <code>Classical.choice</code>, <code>Quot.sound</code>, and <code>propext</code>. Self, sibling, <code>Real.exp</code>, and <code>Real.log</code> are not direct proofDeps. Evidence includes a fresh warning-as-error compile, target-first 2/2 axiom probe, two byte-identical official runs, and 15 independent Mathlib-only Lean controls in two byte-identical runs. A separate control proves the stronger bound \(C&gt;1/d^2+1/p_0\) under the original hypotheses; this is not the original statement. Three path-explicit history snapshots are byte-identical, but no general version independence, external blob verification, Nanoda replay, external third-party review, whole-repository build, physical prediction, or empirical confirmation is claimed.</p></div></section>
</main><script>
(function(){
var ids=['m','beta','alpha','p0'],activeExact=null;
var presets={
 basic:{v:[1,0.5,0,1],exact:{t1:'4',B:'3',t2:'9',C:'13'}},
 absneg:{v:[1,0.5,-7,1],exact:{t1:'4',B:'17',t2:'289',C:'293'}},
 abspos:{v:[1,0.5,7,1],exact:{t1:'4',B:'17',t2:'289',C:'293'}},
 docscale:{v:[0.6,0.5,3,0.25],exact:{t1:'100',B:'37',t2:'5476',C:'5576'}},
 gap:{v:[1,0.999,0,1],exact:{t1:'1000000',B:'1001',t2:'1002001',C:'2002001'}},
 weaker:{v:[-1,-2,5,1],exact:{t1:'1',B:'5',t2:'25',C:'26'}},
 p0neg:{v:[2,1,0,-1],exact:{t1:'1',B:'3',t2:'-9',C:'-8'}},
 betanonpos:{v:[-1,-2,0,1],exact:{t1:'1',B:'0',t2:'0',C:'1'}},
 p0zero:{v:[2,1,0,0],exact:{t1:'1',B:'3',t2:'0',C:'1',totalized:true}},
 meq:{v:[1,1,7,1],exact:{t1:'0',B:'1',t2:'1',C:'1',totalized:true}}
};
function el(id){return document.getElementById(id);}
function value(id){return Number(el(id).value);}
function leanDiv(a,b){return b===0?0:a/b;}
function fmt(x){if(!Number.isFinite(x))return String(x);var nearest=Math.round(x);if(Math.abs(x-nearest)<=1e-9*Math.max(1,Math.abs(x)))return String(nearest);return x.toFixed(9).replace(/0+$/,'').replace(/\.$/,'');}
function status(id,ok,yes,no){el(id).textContent=ok?yes:no;el(id).classList.toggle('ok',ok);el(id).classList.toggle('bad',!ok);}
function setBar(id,labelId,value,max,y,label){
 var zero=280,width=value/max*240,x=value>=0?zero:zero+width,rect=el(id);
 rect.setAttribute('x',x);rect.setAttribute('width',Math.abs(width));rect.setAttribute('y',y);
 rect.setAttribute('fill',value>0?'#7ee2a8':value<0?'#ff7b72':'#8ea4c7');
 var text=el(labelId);text.setAttribute('x',Math.max(35,Math.min(420,x+8)));text.setAttribute('y',y+17);text.textContent=label+'='+fmt(value);
}
function update(){
 var m=value('m'),b=value('beta'),a=value('alpha'),p=value('p0'),d=m-b;
 var hm=m>b,hb=b>0,hp=p>0,valid=hm&&hb&&hp,defined=d!==0&&p!==0;
 var t1=leanDiv(1,d*d),rm=leanDiv(m,d),ra=leanDiv(Math.abs(a),d),B=1+rm+ra,ip=leanDiv(1,p),t2=ip*B*B,C=t1+t2;
 var both=t1>0&&t2>0,lower=t1+ip,stronger=valid&&lower<C;
 ['m','beta','alpha','p0'].forEach(function(id){el(id+'-value').textContent=fmt(value(id));});
 status('hm-status',hm,'erfüllt','verletzt');status('hbeta-status',hb,'erfüllt','verletzt');status('hp0-status',hp,'erfüllt','verletzt');
 status('valid-status',valid,'Originalhypothesen: erfüllt','Originalhypothesen: verletzt');status('math-status',defined,'mathematisch definiert: ja','mathematisch definiert: nein');
 el('term1-value').textContent='T₁ = '+fmt(t1);el('term2-value').textContent='T₂ = '+fmt(t2);el('c-value').textContent='C = '+fmt(C);
 el('ratio-m-value').textContent=fmt(rm);el('ratio-a-value').textContent=fmt(ra);el('bracket-value').textContent=fmt(B);
 el('conclusion').textContent='C>0: '+(C>0)+' · Originaltheorem anwendbar: '+valid;
 el('stronger-status').textContent='Zusatzkontrolle (nicht Originalziel): C>T₁+1/p₀: '+stronger+' · T₁+1/p₀='+fmt(lower);
 var max=Math.max(Math.abs(t1),Math.abs(t2),1e-12);setBar('term1-bar','term1-bar-label',t1,max,66,'T₁');setBar('term2-bar','term2-bar-label',t2,max,136,'T₂');
 el('bar-scale-label').textContent='Skala max(|T₁|,|T₂|)='+fmt(max)+'; Nulllinie x=280; Balkenlänge ≤240';
 status('proof-h1',hm,'live: erfüllt','live: nicht erfüllt');status('proof-h2',hm&&t1>0,'live: erfüllt','live: nicht erfüllt');
 status('proof-hpos',hm&&hb&&rm>0&&ra>=0&&B>0,'live: hq/hq2/hpos erfüllt','live: hq/hq2/hpos nicht erfüllt');
 status('proof-h3',valid&&t2>0,'live: erfüllt','live: nicht erfüllt');status('proof-conclusion',valid&&both&&C>0,'live: erfüllt','live: nicht erfüllt');
 var lines=['Parameter: m='+fmt(m)+', β='+fmt(b)+', α='+fmt(a)+', p₀='+fmt(p),'d=m−β='+fmt(d),
  'hm (m>β): '+hm+' · hβ (β>0): '+hb+' · hp₀ (p₀>0): '+hp,'Originaltheorem anwendbar: '+valid,
  'mathematisch definiert (d≠0 und p₀≠0): '+defined,
  'T₁=1/d²='+fmt(t1)+(d===0?'  [Lean totalisiert; mathematisch undefiniert]':''),
  'm/d='+fmt(rm)+' · |α|/d='+fmt(ra)+' · |α|='+fmt(Math.abs(a)),
  'B=1+m/d+|α|/d='+fmt(B),'1/p₀='+fmt(ip)+(p===0?'  [Lean totalisiert; mathematisch undefiniert]':''),
  'T₂=(1/p₀)·B²='+fmt(t2),'C=T₁+T₂='+fmt(C),'berechneter Wert C>0: '+(C>0),
  'beide Summanden strikt positiv: '+both+(valid?' · Originalroute bestätigt':' · nur Wertetest, kein Originalbeweis'),
  'Zusatzkontrolle C>T₁+1/p₀: '+stronger+' · untere Vergleichsgröße='+fmt(lower)];
 if(!valid)lines.push('Warnung: mindestens eine Originalhypothese ist verletzt; der Originalbeweis wird nicht angewendet.');
 if(!defined)lines.push('Lean-Totalisierung: Division durch 0 wird als 0 ausgewertet; das ist keine mathematische Definiertheit und kein Grenzwert.');
 if(activeExact){var e=activeExact;lines.push((e.totalized?'exakt (Lean-totalisiert): ':'exakt (rationales Preset): ')+'T₁='+e.t1+', B='+e.B+', T₂='+e.t2+', C='+e.C);}
 el('calc').textContent=lines.join(String.fromCharCode(10));
}
document.querySelectorAll('[data-preset]').forEach(function(button){button.onclick=function(){
 var preset=presets[button.getAttribute('data-preset')];ids.forEach(function(id,i){el(id).value=String(preset.v[i]);});activeExact=preset.exact;update();};});
ids.forEach(function(id){el(id).oninput=function(){activeExact=null;update();};});
document.querySelector('.proof-player').addEventListener('proofstep',function(event){el('step-formula').textContent=event.detail.step.getAttribute('data-formula');});
activeExact=presets.basic.exact;update();})();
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
