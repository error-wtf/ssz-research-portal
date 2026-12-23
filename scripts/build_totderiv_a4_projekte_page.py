#!/usr/bin/env python3
"""Generator fuer proofs/totderiv-a4.html (GEMEINSAME 3195a7bc-Seite fuer
die Queue-Items a4-2ec5c2e4eb (projekte) und a4-2fa23dbcce (eigen/ssz,
byte-identische Datei), TotDeriv.a4 aus projekte/mathverify/Mathverify/
E067B2A3Derivative.lean:100). Excerpt-Ansatz (Muster 2g/2h): Gesamtdatei
kompiliert nicht (frisch versucht: Exit 1, 9 Taktik-Fehler), Minimal-Excerpt
Exit 0; deklarationsbezogener A4-Recordabgleich per Excerpt-Deep-Equal
nachgewiesen und frisch reproduziert. Injiziert die Originalquelle byte-exakt.
Run as user error."""

import hashlib
import html
import json
import re
import subprocess
from fractions import Fraction
from pathlib import Path
from portal_shell import migrate_html

PORTAL = Path(__file__).resolve().parent.parent
ROOT = PORTAL
REPO = PORTAL.parent / 'beweise-repo'
OUT = PORTAL / 'proofs/totderiv-a4.html'
SOURCE = REPO / 'projekte/mathverify/Mathverify/E067B2A3Derivative.lean'
EVIDENCE_REL = 'data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4'
RECEIPT = PORTAL / EVIDENCE_REL / 'receipt.json'
PIN_REL = 'data/proof-atlas/kernel-exports/totderiv_a4.jsonl'
FULL_HASH = '3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a'
SIGNATURE = 'noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2'
UNIT = 'a4-2ec5c2e4eb'
SISTER_EIGEN = 'a4-2fa23dbcce'
SISTER_KORREKTUR = 'a4-0d6546b1a1'
TARGET = 'TotDeriv.a4'

src_bytes = SOURCE.read_bytes()
assert hashlib.sha256(src_bytes).hexdigest() == FULL_HASH
src_text = src_bytes.decode('utf-8')
src_lines = src_text.splitlines()
assert len(src_lines) == 197, len(src_lines)
assert src_lines[99] == SIGNATURE, src_lines[99]
assert src_lines[98] == 'noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2'
assert src_lines[100] == 'noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q'
assert src_lines[101] == 'noncomputable def a3closed (r p F q : ℝ) : ℝ := q * (p * r ^ 2 / 4 - r * F / 2)'
# eigen/ssz byte-identisch (geteilte Seite fuer beide Items)
assert (REPO / 'eigen/ssz/Mathverify/E067B2A3Derivative.lean').read_bytes() == src_bytes
SOURCE_HTML = html.escape(src_text)
HIGHLIGHT_HTML = html.escape('\n'.join(src_lines[97:102]))  # Zeilen 98-102

receipt = json.loads(RECEIPT.read_text(encoding='utf-8'))
assert receipt['unit'] == UNIT and receipt['declaration'] == TARGET
fca = receipt['wholeFileStatus']['freshCompileAttempt']
assert fca['exitCode'] == 1
assert fca['errorLineNumbers'] == [78, 80, 88, 116, 128, 131, 151, 168, 186]
assert fca['errorCount'] == 9
me = receipt['minimalExcerpt']
assert me['exitCode'] == 0
assert me['recordEqualsPin'] is True
assert me['kernelExport']['targetRecord']['name'] == TARGET
assert me['kernelExport']['targetRecord']['kind'] == 'def'
assert me['axiomProbe']['exitCode'] == 0
assert set(me['axiomProbe']['axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
assert me['axiomProbe']['noSorryAx'] is True
RECEIPT_SHA = hashlib.sha256(RECEIPT.read_bytes()).hexdigest()
REPRODUCTION = PORTAL / EVIDENCE_REL / 'reproduction/reproduction.json'
REPRODUCTION_SHA = hashlib.sha256(REPRODUCTION.read_bytes()).hexdigest()
ADDENDUM = PORTAL / EVIDENCE_REL / 'integrity-addendum.json'
ADDENDUM_SHA = hashlib.sha256(ADDENDUM.read_bytes()).hexdigest()
addendum = json.loads(ADDENDUM.read_text(encoding='utf-8'))
assert all(finding['resolution'] == 'closed' for finding in addendum['findings'])
reproduction = json.loads(REPRODUCTION.read_text(encoding='utf-8'))
assert reproduction['ok'] is True and reproduction['recordEqualsPin'] is True
assert reproduction['exitCodes'] == {'compile': 0, 'kernelExport': 0, 'axiomProbe': 0}
EXCERPT_SOURCE = PORTAL / EVIDENCE_REL / 'minimal-excerpt-E067B2A3Derivative.lean'
_excerpt_parts = []
for _start, _end in [(1, 1), (21, 28), (98, 100), (189, 189)]:
    _excerpt_parts.extend(src_lines[_start - 1:_end])
assert EXCERPT_SOURCE.read_text(encoding='utf-8') == '\n'.join(_excerpt_parts) + '\n'
EXCERPT_SOURCE_SHA = hashlib.sha256(EXCERPT_SOURCE.read_bytes()).hexdigest()
PIN_SHA = hashlib.sha256((PORTAL / PIN_REL).read_bytes()).hexdigest()
EXCERPT_OLEAN_SHA = me['oleanSha256']
EXCERPT_LOG_SHA = me['logSha256']
EXPORT_LOG_SHA = me['kernelExport']['logSha256']
PROBE_LOG_SHA = me['axiomProbe']['logSha256']
FULLFILE_LOG_SHA = fca['logSha256']
DECL_LINE_SHA = receipt['declarationLine']['sha256']
CROSS_REF_SHA = receipt['wholeFileStatus']['crossReference']['referencedReceiptSha256']
RECORD_COUNT = me['kernelExport']['recordCount']
REPO_HEAD = receipt['repoHeadAtEvidenceTime']
CURRENT_HEAD = subprocess.check_output(['git', '-C', str(REPO), 'rev-parse', 'HEAD'], text=True).strip()
# Gepinnte Dateien muessen zwischen Evidenz-HEAD und aktuellem HEAD byte-identisch sein
for _rel in ['projekte/mathverify/Mathverify/E067B2A3Derivative.lean',
             'eigen/ssz/Mathverify/E067B2A3Derivative.lean',
             'forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean']:
    subprocess.check_call(['git', '-C', str(REPO), 'diff', '--quiet', REPO_HEAD, CURRENT_HEAD, '--', _rel])
record = me['kernelExport']['targetRecord']
pin_lines = (PORTAL / PIN_REL).read_text(encoding='utf-8').splitlines()
assert pin_lines[0] == 'KERNEL_EXPORT_BEGIN' and pin_lines[-1].startswith('KERNEL_EXPORT_END')
assert json.loads(pin_lines[1]) == record, 'Pin-Record != Excerpt-Record (Deep-Equal)'
assert record['elaboratedType'] == 'Real → Real → Real'
assert set(record['axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
assert receipt['declarationLine']['byteIdenticalAcrossVersions'] is True

PROOF_DEPS_HTML = '\n'.join(f'<li><code>{html.escape(d)}</code></li>' for d in record['proofDeps'])
AXIOMS_HTML = ', '.join(f'<code>{a}</code>' for a in sorted(record['axioms']))

# Beispiele exakt rational (Fraction), Generator-Assertion a4 = F*q/2
EXAMPLES = [(2, 4), (1, -2), (0, 5), (3, 0), (-2, -4), (Fraction(1, 4), Fraction(3, 2))]
rows = []
for F, q in EXAMPLES:
    Ff, qf = Fraction(F), Fraction(q)
    a4 = Ff * qf / 2
    assert a4 == Ff * qf / 2
    rows.append('<tr><td>{}</td><td>{}</td><td>{}</td></tr>'.format(
        float(Ff) if Ff.denominator != 1 else Ff.numerator,
        float(qf) if qf.denominator != 1 else qf.numerator,
        float(a4) if a4.denominator != 1 else a4.numerator))
EXAMPLE_ROWS_HTML = '\n'.join(rows)

LATEX = r"""\[
a_4(F,q)=\frac{F\,q}{2}
\]
Die Definition ist total auf \(\mathbb{R}^2\) (einziger Nenner: die Konstante 2).
\(a_4\) ist eine <em>bilineare</em> Form: \(a_4(F_1+F_2,q)=a_4(F_1,q)+a_4(F_2,q)\),
\(a_4(F,q_1+q_2)=a_4(F,q_1)+a_4(F,q_2)\) und \(a_4(\lambda F,q)=\lambda\,a_4(F,q)\).
Im Slot-Kontext des Moduls (E-067c-B2b) gilt
\[
a_3(r,p,F,q)=-\frac{p\,a_1(r,q)}{2}-r\,a_4(F,q)
=-\frac{p\,a_1(r,q)}{2}-\frac{r\,F\,q}{2},
\]
d.\,h. \(a_4\) liefert in \(a_3\) den Term \(-r\,F\,q/2\); in der geschlossenen Form
\(a_3^{\mathrm{closed}}=q\,(p\,r^2/4-r\,F/2)\) entspricht das genau \(q\cdot(-r\,F/2)\).
Unter dem abstrakten Leibniz-Operator \(D\) (structure \(\textit{TotDeriv}\)) folgt aus der
Produktregel-Form (aus den TotDeriv-Axiomen plus \(a_4\)-Definition ableitbar; <code>deriv_scale_q2</code> in dieser Fassung fehlerhaft, in der Korrekturfassung bewiesen):
\[
D(a_4(F,q))=\frac{D(F)\,q+F\,D(q)}{2}.
\]"""

TEMPLATE = r"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="../favicon.ico">
<title>TotDeriv.a4 – 3195a7bc-Fassung (projekte + eigen/ssz; Gesamtdatei kompiliert nicht, Excerpt-Ansatz)</title>
<link rel="stylesheet" href="../assets/css/proof-page.css"><script defer src="../assets/js/proof-page.js"></script></head>
<body><main>
<header id="theorem-detail"><span class="badge">ÖFFENTLICHE DEFINITION · 3195a7bc-FASSUNG (projekte + eigen/ssz, byte-identisch) · GESAMTDATEI KOMPILIERT NICHT (9 TAKTIK-FEHLER) · EXCERPT-ANSATZ (EXIT 0) · A4-RECORDABGLEICH NACHGEWIESEN</span>
<h1><code>TotDeriv.a4</code> <span class="muted">— 3195a7bc-Fassung <code>3195a7bc…</code> (geteilte Seite für projekte + eigen/ssz)</span></h1>
<p class="muted">Individuelle Definitionsseite · Queue-Items <code>a4-2ec5c2e4eb</code> (projekte) und <code>a4-2fa23dbcce</code> (eigen/ssz, byte-identische Datei) · Queue-Pin-Commit <code>b5b44c4</code> (Repo-HEAD zur Evidenz <code>@@REPO_HEAD@@</code>, Integritätsaudit am HEAD <code>@@CURRENT_HEAD@@</code>; gepinnte Dateien byte-identisch) · <code>projekte/mathverify/Mathverify/E067B2A3Derivative.lean:100</code> (eigen/ssz ebenso Zeile 100; Namespace <code>TotDeriv</code>)<br>
Quell-SHA-256: <code>3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a</code><br>
Kernel-Name: <code>TotDeriv.a4</code> (öffentlich, exakter FullName-Abgleich). Namenskollision transparent: denselben FullName teilen drei Queue-Items (<code>a4-2ec5c2e4eb</code> projekte, <code>a4-2fa23dbcce</code> eigen/ssz, <code>a4-0d6546b1a1</code> Korrekturfassung); die Deklarationszeile ist in allen drei Fassungen <strong>byte-identisch</strong> (Zeilen-SHA-256 <code>86539368…</code>, Zeilen 100/100/99). Der <strong>Recordabgleich für genau TotDeriv.a4 ist nachgewiesen</strong>: der Minimal-Excerpt der projekte-Fassung exportiert einen deep-JSON-gleichen Record zum Pin aus der Korrekturfassung. Die eigen/ssz-Fassung ist über die hash-verifizierte Byte-Identität der Quelldatei abgedeckt, nicht durch einen eigenen Record-Export. Keine allgemeine Versionunabhängigkeit und kein Gesamtdatei-Erfolg werden daraus abgeleitet.</p>
<p><a href="https://github.com/error-wtf/beweise/blob/b5b44c41028742449ac9ce5bdf80b3219718f2b6/projekte/mathverify/Mathverify/E067B2A3Derivative.lean#L100">Original-Lean-Quelle projekte (GitHub, Zeile 100)</a> ·
<a href="https://github.com/error-wtf/beweise/blob/b5b44c41028742449ac9ce5bdf80b3219718f2b6/eigen/ssz/Mathverify/E067B2A3Derivative.lean#L100">eigen/ssz (GitHub, Zeile 100)</a> ·
<a href="../data/proof-atlas/kernel-exports/totderiv_a4.jsonl">Deklarations-Kernel-Pin</a> ·
<a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/receipt.json">Evidenz-Receipt</a> ·
<a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/integrity-addendum.json">Integritätsaddendum</a> (SHA-256 <code>@@ADDENDUM_SHA@@</code>) ·
<a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/reproduction/reproduction.json">Clean-room-Reproduktionsreport</a> ·
<a href="../scripts/reproduce_a4_projekte_excerpt.py">Reproduktionsskript</a> ·
<a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/minimal-excerpt-E067B2A3Derivative.lean">Versionierte Excerpt-Quelle</a> ·
<a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/minimal-excerpt-compile-E067B2A3Derivative.log">Excerpt-Compile-Log (Exit 0)</a> ·
<a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/whole-file-compile-attempt-E067B2A3Derivative.log">Gesamtdatei-Versuch (Exit 1)</a> ·
<a href="totderiv-a4-korrektur.html">Schwesterseite: Korrekturfassung 7d005c89… (Ganzdatei kompiliert)</a> ·
<a href="totderiv-a3closed.html">Schwesterseite: a3closed 3195a7bc (Muster dieser Seite)</a></p></header>

<section class="panel" id="version-status"><h2>Versionsstatus dieser Datei — verbindlich lesen</h2>
<p>Diese Seite kuratiert die Deklaration <code>TotDeriv.a4</code> aus der <strong>3195a7bc-Fassung</strong> (<code>projekte/mathverify/Mathverify/E067B2A3Derivative.lean</code>, SHA-256 <code>3195a7bc…</code>, 197 Zeilen; die eigen/ssz-Datei ist byte-identisch und wird von dieser Seite mitkuratiert). Der ehrliche Status ist:</p>
<table><tr><th>Aspekt</th><th>Status und Evidenz</th></tr>
<tr><td><strong>Gesamtdatei kompiliert NICHT</strong></td><td>Frischer Compile-Versuch der Originaldatei am Repo-HEAD zur Evidenz (<code>@@REPO_HEAD@@</code>; Datei seither byte-identisch, aktueller HEAD <code>@@CURRENT_HEAD@@</code>) mit <code>-DwarningAsError=true</code>: <strong>Exit 1</strong>, exakt <strong>9 Taktik-Fehler</strong> in Theorem-Beweisskripten (Zeilen 78/80/88/116/128/131/151/168/186), <strong>keiner auf den Slot-Definitionszeilen 98–102</strong>. Log-SHA-256 <code>@@FULLFILE_LOG_SHA@@</code>. <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/whole-file-compile-attempt-E067B2A3Derivative.log">Versuchs-Log</a>. Querscheck: Die Evidenz der Einheit <code>a3closed-1122fca9d3</code> dokumentierte bei Pin-Commit <code>b5b44c4</code> für die byte-identische eigen/ssz-Datei exakt dieselben 9 Fehlerzeilen (Receipt-SHA-256 <code>@@CROSS_REF_SHA@@</code>).</td></tr>
<tr><td><strong>Excerpt-Ansatz (Exit 0)</strong></td><td>Minimal-Excerpt aus byte-exakten Zeilenbereichen (Zeile 1 Import, 21–28 structure TotDeriv + namespace, 98–100 Slot-Kommentar/a1/a4, 189 end TotDeriv), als Modul <code>E067B2A3Derivative</code> kompiliert mit <code>-DwarningAsError=true</code>: <strong>Exit 0</strong>, olean-SHA-256 <code>@@EXCERPT_OLEAN_SHA@@</code>, Log-SHA-256 <code>@@EXCERPT_LOG_SHA@@</code> (Empty-Digest; das leere Log allein ist kein positiver Exit-Nachweis). <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/minimal-excerpt-compile-E067B2A3Derivative.log">Excerpt-Log</a>. Frisch reproduzierte Exit-Codes und Hashes: <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/reproduction/reproduction.json">Reproduktionsreport</a>. Ehrlich: der Auszug ist <strong>kein Ersatz</strong> für den Gesamt-Compile.</td></tr>
<tr><td><strong>Versionierte Clean-room-Reproduktion</strong></td><td>Frischer Prozess mit vorab fixierten Quellen-, Excerpt-, Probe-, Exporter- und Pin-Hashes sowie gepinnter Lean-/Paketrevisionen: Compile/Export/Axiom-Probe jeweils Exit 0, 21 Records, A4-Record deep-JSON-gleich, nur Standardaxiome. <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/reproduction/reproduction.json">reproduction.json</a> SHA-256 <code>@@REPRODUCTION_SHA@@</code>; Excerpt-Quelle SHA-256 <code>@@EXCERPT_SOURCE_SHA@@</code>. Keine externe Drittprüfung und kein Gesamtdatei-Erfolg.</td></tr>
<tr><td><strong>Deklarationsbezogener Recordabgleich</strong></td><td>Der Kernel-Export auf dem Excerpt-Olean (<code>@@RECORD_COUNT@@</code> Records, trustLevel 0 gemäß Exporter <code>scripts/export_kernel_deps.lean</code> Z. 117, Export-Log-SHA <code>@@EXPORT_LOG_SHA@@</code>) liefert den Record <code>TotDeriv.a4</code> <strong>deep-JSON-gleich</strong> mit dem Pin <a href="../data/proof-atlas/kernel-exports/totderiv_a4.jsonl">totderiv_a4.jsonl</a> (SHA-256 <code>@@PIN_SHA@@</code>) aus dem Ganzdatei-Export der Korrekturfassung. Das belegt die Gleichheit der enthaltenen Record-Felder für diesen einen Deklarationsabgleich. Der Record enthält <strong>kein Wertterm-Feld</strong>; der Definitionsrumpf folgt aus der byte-identischen Quellzeile. Für eigen/ssz gilt die Abdeckung über die byte-identische Quelldatei, nicht über einen eigenen Export. Frisch reproduziert mit versionierten Eingaben: <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/reproduction/reproduction.json">Report</a> (SHA-256 <code>@@REPRODUCTION_SHA@@</code>). kind=<code>def</code>, Typ <code>ℝ→ℝ→ℝ</code>, Axiome transitiv nur die 3 Standardaxiome.</td></tr>
<tr><td>Deklarations-Axiom-Probe</td><td>Frisch auf dem Excerpt, nur <code>TotDeriv.a4</code> (Ziel voran): Exit 0, nur <code>propext</code>/<code>Classical.choice</code>/<code>Quot.sound</code>, kein sorryAx. Log-SHA-256 <code>@@PROBE_LOG_SHA@@</code> — <strong>byte-identisch</strong> mit dem Probe-Log der Korrekturfassung (deterministische Reproduktion über Fassungen). <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/axiom-probe-excerpt-a4.log">Probe-Log</a>.</td></tr>
<tr><td>Ableitungs-Theoreme DIESER Fassung</td><td>Präziser Status laut Fehlerrecovery-<code>#print axioms</code>-Ausgabe am Ende des Ganzdatei-Compile-Logs: <strong>sorryAx</strong> tragen genau <code>deriv_a3_prule</code> (Z. 135–153), <code>deriv_a3closed_explicit</code> (ab Z. 163) und <code>deriv_forms_consistent</code> (ab Z. 177); <code>a3_eq_closed</code> (Z. 105–107) und <code>deriv_a3_eq_closed</code> (ab Z. 157) zeigen dort <strong>nur Standardaxiome</strong> (die Ganzdatei scheitert dennoch als Ganzes an 9 Taktik-Fehlern). Das Produktregel-Labor unten veranschaulicht die <strong>aus den TotDeriv-Axiomen plus a4-Definition ableitbare</strong> Formel <code>D(a4) = (D F·q + F·D q)/2</code> (in <code>deriv_scale_q2</code> Z. 122–131 dieser Fassung selbst fehlerhaft, bewiesen erst in der Korrekturfassung Z. 120–128) — es ist <strong>kein verifiziertes Theorem dieser Fassung</strong>. Verifiziert bewiesen ist der Ableitungs-Kontext erst in der <a href="totderiv-a4-korrektur.html">Korrekturfassung 7d005c89…</a> (dort Ganzdatei-Compile Exit 0).</td></tr>
<tr><td>Head-Bewegung (transparent)</td><td>Queue-Pin-Commit <code>b5b44c4</code>; Repo-HEAD zur Evidenz <code>@@REPO_HEAD@@</code> (paralleler RH_A11-Forschungscommit einer anderen Session), zwischenzeitlich weitergezogen auf <code>@@CURRENT_HEAD@@</code> (weitere parallele RH_A11-Commits). Die gepinnten Dateien sind <strong>byte-identisch</strong> geblieben (frisch per <code>git diff</code> zwischen den HEADs sowie Content-Hashes am aktuellen HEAD verifiziert); alle Compiles/Proben dieser Evidenz liefen am Evidenz-HEAD. Die Curation-Currentness prüft Content-Hashes, nicht den Commit.</td></tr></table></section>

<section class="panel" id="definition-panel"><h2>Exakte Definition, Voraussetzungen und Intuition</h2>
<p><strong>Aussage (Definition):</strong> Für alle <code>F, q ∈ ℝ</code> ist</p>
<p><code>a4(F, q) = F · q / 2</code></p>
<p><strong>Elaborierter Typ (Kernel-Record):</strong> <code>ℝ → ℝ → ℝ</code>. <strong>Definitionsrumpf laut byte-identischer Quellzeile 100:</strong> <code>fun F q =&gt; F * q / 2</code>. Der Kernel-Record enthält <strong>kein Wertterm-Feld</strong>.</p>
<p><strong>Rolle im Modul:</strong> <code>a4</code> ist der <strong>F-q-Slot</strong> der E-067-Slot-Konvention (<code>a1 = −r²·q/2</code> Zeile 99, <code>a4 = F·q/2</code> Zeile 100, <code>a3 = −p·a1/2 − r·a4</code> Zeile 101, <code>a3closed = q·(p·r²/4 − r·F/2)</code> Zeile 102; <code>r</code>, <code>p</code>, <code>F</code>, <code>q</code> sind im Modul freie reelle Parameter). In <code>a3</code> geht <code>a4</code> mit Radialfaktor <code>r</code> ein und liefert den Term <code>−r·F·q/2</code>; die Ring-Identität <code>a3_eq_closed</code> (Zeilen 105–107) zeigt die Übereinstimmung mit der geschlossenen Form — diese Zeilen sind von den 9 Compile-Fehlern <strong>nicht</strong> betroffen. <strong>Ableitungs-Kontext:</strong> Aus den TotDeriv-Axiomen (<code>hmul</code>, <code>div_two</code>) plus der <code>a4</code>-Definition folgt <code>D(a4) = (D F·q + F·D q)/2</code> (analog in <code>deriv_scale_q2</code> — in dieser Fassung Z. 122–131 selbst fehlerhaft, bewiesen erst in der Korrekturfassung Z. 120–128); <code>deriv_a3_prule</code> wendet die Produktregel auf <code>r·a4</code> an (<code>h2</code>), wobei <code>T.D (a4 F q)</code> unexpandiert bleibt — <strong>in dieser 3195a7bc-Fassung ist das Theorem sorryAx-admittiert</strong>, verifiziert erst in der Korrekturfassung. Das Produktregel-Labor instanziiert die ableitbare Formel.</p>
<p><strong>Voraussetzungen:</strong> keine — die Definition ist total auf ℝ² (einziger Nenner: die Konstante 2). <strong>Abhängigkeiten:</strong> der Wertterm referenziert fachlich nur <code>F</code>, <code>q</code> und Ring-Operationen; der im Kernel-Record erscheinende Eintrag <code>TotDeriv.a1._proof_1</code> ist ein auto-generiertes OfNat-Literal-2-Hilfslemma (zuerst benötigt im Rumpf von <code>a1</code>), <strong>keine fachliche Abhängigkeit von a1</strong>.</p>
<details><summary>Exakte LaTeX-Quelle</summary><pre>@@LATEX@@</pre></details></section>

<section id="visualization"><h2>Interaktive Visualisierung: Bilinear-Explorer und Produktregel-Labor</h2>
<div class="panel" id="explorer-panel"><h3>Bilinear-Explorer: a4(F,q) = F·q/2 in der (F,q)-Ebene</h3>
<p class="small muted">Schrittweite 0.25: alle Slider-Werte sind dyadisch (k/4); alle Zwischenergebnisse bleiben dyadisch mit Nenner ≤ 32 und sind in float64 <strong>exakt</strong> darstellbar. Die Farbfläche zeigt Vorzeichen und Größe von <code>a4</code> in der (F,q)-Ebene (blau: positiv, rot: negativ); die Hyperbeläste sind Niveaulinien <code>a4 = +1</code> bzw. <code>a4 = −1</code> (d. h. <code>F·q = ±2</code>). Der Marker zeigt die aktuelle Parameterwahl. Dieselbe Mathematik wie auf der Korrektur-Schwesterseite — die Definition ist in allen Fassungen byte-identisch.</p>
<div class="controls"><label>F <input id="F" type="range" min="-5" max="5" step="0.25" value="2"></label>
<label>q <input id="q" type="range" min="-5" max="5" step="0.25" value="4"></label>
<label>r (Kontext) <input id="r" type="range" min="-5" max="5" step="0.25" value="1"></label></div>
<pre id="slot-calc" class="viz-output" aria-live="polite"></pre>
<svg id="contour-svg" viewBox="0 0 640 420" width="100%" role="img" aria-label="Vorzeichen- und Niveaudarstellung von a4 in der F-q-Ebene"></svg>
<p id="contour-note" class="small muted" aria-live="polite"></p></div>
<div class="panel" id="prule-panel"><h3>Produktregel-Labor: D(a4) = (D F·q + F·D q)/2</h3>
<p class="small muted">Instanziierung des abstrakten Leibniz-Operators <code>D</code> aus der structure <code>TotDeriv</code>: <code>F</code> und <code>q</code> werden als lineare Funktionen mit Werten <code>F, q</code> und Ableitungen <code>DF, Dq</code> gewählt. Das Labor instanziiert die Produktregel-Form <code>D(a4) = (D F·q + F·D q)/2</code>, die aus den TotDeriv-Axiomen plus der <code>a4</code>-Definition folgt (analog in <code>deriv_scale_q2</code>, Zeilen 120–128 der Korrekturfassung, bewiesen). <strong>Wichtig:</strong> In dieser 3195a7bc-Fassung ist <code>deriv_a3_prule</code> sorryAx-admittiert (eines von genau drei sorryAx-tragenden Theoremen dieser Fassung laut Fehlerrecovery-<code>#print axioms</code> im Ganzdatei-Log, s. Versionstabelle) — das Labor ist eine Veranschaulichung der ableitbaren Formel, <strong>kein verifiziertes Theorem dieser Fassung</strong>; verifiziert ist der Kontext erst in der Korrekturfassung. Bei dyadischen Slider-Werten ist die Rechnung float64-exakt.</p>
<div class="controls"><label>DF <input id="DF" type="range" min="-3" max="3" step="0.25" value="1"></label>
<label>Dq <input id="Dq" type="range" min="-3" max="3" step="0.25" value="0.5"></label></div>
<pre id="prule-calc" class="viz-output" aria-live="polite"></pre></div>
</section>

<section id="proof-player" class="proof-player" tabindex="0"><h2>Individueller Definitions- und Herleitungsplayer</h2><div class="panel">
<p class="small muted">Die fünf Schritte sind mathematisch autoriert und mit den tatsächlichen Quellstellen dieser 3195a7bc-Fassung verbunden (Zeilen 98–102, 105–107 sowie Kernel-Fakten). Es werden keine Tactic-InfoTree-Zwischenziele erfunden; die Lean-Zeilen in Schritt 1–3 sind wörtlicher Originalquelltext (Volltext im Quellenblock unten), Schritt 4–5 zeigen autorierte Kommentar-Annotationen (<code>--</code>-präfixiert), keine Quellzeilen. Die Zeile <strong>Schritt-Rechnung</strong> rechnet bei jedem Schritt mit den <em>aktuellen Labor-Werten</em> live mit.</p>
<div class="controls"><button id="prev">◀</button><button id="next">▶</button><button id="play">Automatisch ▶</button><button id="reset">↺</button><button id="fullscreen">Vollbild</button><label>Tempo <input id="speed" type="range" min="500" max="4000" step="100" value="1800"></label><span id="step-count"></span></div>
<input id="step-slider" type="range" min="0" max="4" value="0" style="width:100%" aria-label="Herleitungsschritt auswählen">
<pre id="step-calc" class="viz-output" aria-live="polite"></pre>
<article class="step active"><h3>1. Die Definition a4 (Ziel-Deklaration)</h3>
<p><code>a4(F, q) = F·q/2</code> (Zeile 100) — die Ziel-Deklaration dieser Seite. Die Definition ist total auf ℝ² (einziger Nenner: die Konstante 2) und <strong>bilinear</strong>: linear in <code>F</code> bei festem <code>q</code> und linear in <code>q</code> bei festem <code>F</code>. Der Bilinear-Explorer zeigt das: Niveaulinien sind Hyperbeln <code>F·q = const</code>. Die Deklaration selbst elaboriert fehlerfrei (Minimal-Excerpt, Exit 0) — die 9 Compile-Fehler der Gesamtdatei liegen ausschließlich in Theorem-Beweisskripten.</p>
<pre>noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2</pre></article>
<article class="step"><h3>2. Einbettung in die Slot-Konvention</h3>
<p>Der Modulkommentar (Zeile 98) legt die E-067-Slot-Konvention fest: <code>a1 = −r²·q/2</code> (Zeile 99), <code>a4 = F·q/2</code> (Zeile 100), <code>a3 = −p·a1/2 − r·a4</code> (Zeile 101), <code>a3closed = q·(p·r²/4 − r·F/2)</code> (Zeile 102). <code>a4</code> ist der Slot, der die Parameter <code>F</code> und <code>q</code> koppelt; in <code>a3</code> geht er mit Radialfaktor <code>r</code> ein. <code>r</code>, <code>p</code>, <code>F</code>, <code>q</code> sind im Modul freie reelle Parameter (die Repo-Konvention <code>q = √(f·h)</code>, <code>F = 2−φ</code> ist physikalisch motiviert, aber nicht Teil der formalisierten Definition).</p>
<pre>/-- Slot-Definitionen. -/
noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2
noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2
noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q</pre></article>
<article class="step"><h3>3. Beitrag in a3 und Ring-Identität</h3>
<p>In <code>a3</code> liefert <code>a4</code> den Term <code>−r·a4(F,q) = −r·F·q/2</code>. Das Theorem <code>a3_eq_closed</code> (Zeilen 105–107, <code>simp only [a3, a1, a4, a3closed]; ring</code>) beweist <code>a3 = a3closed</code> allgemein über ℝ⁴: in der geschlossenen Form entspricht der <code>a4</code>-Beitrag genau <code>q·(−r·F/2) = −r·F·q/2</code>. Diese Zeilen gehören <strong>nicht</strong> zu den 9 fehlerhaften Zeilen — die Identität ist in dieser Fassung intakt. Die Schritt-Rechnung zeigt beide Terme mit den aktuellen Werten (bei dyadischen Werten exakt gleich).</p>
<pre>theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by
  simp only [a3, a1, a4, a3closed]
  ring</pre></article>
<article class="step"><h3>4. Produktregel-Kontext: D(a4) aus den TotDeriv-Axiomen</h3>
<p><code>deriv_a3_prule</code> (3195a7bc-Fassung Zeilen 135–153; Korrekturfassung Zeilen 131–155) wendet die Produktregel auf <code>r·a4</code> an (<code>h2</code>), wobei <code>T.D (a4 F q)</code> auf der rechten Seite unexpandiert bleibt. Aus den TotDeriv-Axiomen plus der <code>a4</code>-Definition folgt die Expansion <code>D(a4(F,q)) = (D F·q + F·D q)/2</code> (analog in <code>deriv_scale_q2</code> — in dieser Fassung Z. 122–131 selbst fehlerhaft, bewiesen erst in der Korrekturfassung Z. 120–128). <strong>Ehrlich für diese Fassung:</strong> <code>deriv_a3_prule</code> ist hier <strong>sorryAx-admittiert</strong> (Fehlerrecovery-<code>#print axioms</code> im Ganzdatei-Log; eines von genau drei sorryAx-tragenden Theoremen dieser Fassung neben <code>deriv_a3closed_explicit</code> und <code>deriv_forms_consistent</code>) — das Theorem ist erst in der <a href="totderiv-a4-korrektur.html">Korrekturfassung</a> verifiziert bewiesen. Das Produktregel-Labor instanziiert die ableitbare Formel mit veränderbaren Werten und Ableitungen (Veranschaulichung, kein formaler Beweis dieser Fassung).</p>
<pre>-- deriv_a3_prule (3195a7bc-Fassung, Z. 135-153): sorryAx-admittiert
-- (Ganzdatei-Compile scheitert an 9 Taktik-Fehlern in Theorem-Beweisskripten;
--  keiner auf den Slot-Definitionszeilen 98-102)
-- Ableitbare Formel: D(a4(F,q)) = (D F·q + F·D q)/2
-- (aus TotDeriv-Axiomen hmul/div_two + a4-Definition; analog deriv_scale_q2)</pre></article>
<article class="step"><h3>5. Kernel-Fakten, Verifikation und ehrlicher Scope</h3>
<p>Kernel-Pin (in Einheit <code>a4-0d6546b1a1</code> aus dem Ganzdatei-Export der Korrekturfassung extrahiert; <strong>deklarationsbezogener Recordabgleich nachgewiesen</strong> durch deep-JSON-Gleichheit des Excerpt-Records der projekte-Fassung mit dem Pin): <code>kind = def</code>, elaborierter Typ <code>ℝ → ℝ → ℝ</code>, Axiome transitiv nur <code>propext</code>/<code>Classical.choice</code>/<code>Quot.sound</code>. Der Definitionsrumpf <code>fun F q =&gt; F * q / 2</code> stammt aus der byte-identischen Quellzeile 100; der Record enthält kein Wertterm-Feld. <code>proofDeps</code> enthalten <code>TotDeriv.a1._proof_1</code> — ein auto-generiertes OfNat-Literal-2-Hilfslemma, <strong>keine fachliche Abhängigkeit von a1</strong>. Deklarations-Axiom-Probe frisch auf dem Excerpt und in der Clean-room-Reproduktion: nur Standardaxiome, kein sorryAx. <strong>Ganzdatei-Status:</strong> diese 3195a7bc-Fassung kompiliert <strong>nicht</strong> als Ganzes (frisch versucht: Exit 1, 9 Taktik-Fehler, keiner auf den Slot-Definitionszeilen); die Deklaration selbst elaboriert fehlerfrei (Minimal-Excerpt Exit 0). <strong>Scope:</strong> mathematische Definition samt Slot-Einbettung — keine physikalische Uhrenselektion oder Metrik-Aussage; genau <code>deriv_a3_prule</code>, <code>deriv_a3closed_explicit</code> und <code>deriv_forms_consistent</code> sind in dieser Fassung sorryAx-admittiert (Fehlerrecovery-<code>#print axioms</code> im Ganzdatei-Log; <code>a3_eq_closed</code> und <code>deriv_a3_eq_closed</code> zeigen dort nur Standardaxiome) — verifiziert erst in der Korrekturfassung.</p>
<pre>-- Kernel-Pin TotDeriv.a4 (Auszug):
-- kind: def, elaboratedType: Real → Real → Real
-- axioms: [propext, Classical.choice, Quot.sound]  (transitiv, kein sorryAx)
-- A4-Recordabgleich nachgewiesen: Excerpt-Record deep-JSON-gleich mit Pin; nur dieser Record
-- Ganzdatei 3195a7bc: exit 1 (9 Taktik-Fehler, keiner auf Slot-Defs 98-102)
-- Minimal-Excerpt: exit 0 (-DwarningAsError=true)</pre></article>
</div></section>

<section><h2>Beispiele, Grenzfälle und Einordnung</h2><div class="grid">
<div class="panel"><h3>Berechnete Beispiele (exakt rational)</h3>
<table><tr><th>F</th><th>q</th><th>a4 = F·q/2</th></tr>
@@EXAMPLE_ROWS@@
</table>
<p class="small muted">Alle Werte mit exakter rationaler Arithmetik gerechnet (Generator, Fraction).</p></div>
<div class="panel"><h3>Grenzfälle</h3>
<ul>
<li><strong>F = 0 oder q = 0:</strong> <code>a4 = 0</code> (degeneriert; die Niveaulinie <code>a4 = 0</code> ist das Achsenkreuz).</li>
<li><strong>Vorzeichen:</strong> <code>a4 &gt; 0</code> genau in den Quadranten I/III, <code>a4 &lt; 0</code> in II/IV — im Explorer als Blau/Rot sichtbar.</li>
<li><strong>Bilinearität:</strong> <code>a4(F₁+F₂, q) = a4(F₁,q) + a4(F₂,q)</code> und <code>a4(λF, q) = λ·a4(F,q)</code>.</li>
<li><strong>Keine Definitionslücken:</strong> einziger Nenner ist die Konstante 2; die Definition ist total auf ℝ².</li>
<li><strong>Produktregel-Grenzfall:</strong> bei <code>DF = Dq = 0</code> (konstante Parameter) verschwindet <code>D(a4)</code> im Labor.</li>
</ul></div>
<div class="panel"><h3>Einordnung und Gültigkeitsgrenzen</h3>
<p><strong>Was hier verifiziert ist:</strong> die Deklaration <code>a4</code> elaboriert fehlerfrei (Minimal-Excerpt, Exit 0 mit <code>-DwarningAsError=true</code>); für genau ihren Kernel-Record ist die deep-JSON-Gleichheit mit dem Korrektur-Pin nachgewiesen und frisch reproduziert (Typ, Abhängigkeiten und Axiome als Record-Felder; der Definitionsrumpf stammt aus der byte-identischen Quellzeile, nicht aus einem Record-Feld); die deklarationsbezogene Axiom-Probe zeigt nur Standardaxiome; die Slot-Einbettung (<code>a3</code>, <code>a3_eq_closed</code> Zeilen 101/105–107) ist von den Compile-Fehlern nicht betroffen. Das Produktregel-Labor ist ausdrücklich <strong>nicht</strong> Teil der verifizierten Herleitung dieser Fassung.</p>
<p><strong>Was hier nicht behauptet wird:</strong> kein Compile-/Replay-Erfolg der Gesamtdatei dieser Fassung (frisch versucht: Exit 1, 9 Taktik-Fehler); genau <code>deriv_a3_prule</code>, <code>deriv_a3closed_explicit</code> und <code>deriv_forms_consistent</code> sind in dieser Fassung <strong>sorryAx-admittiert</strong> (Fehlerrecovery-<code>#print axioms</code> im Ganzdatei-Log) — verifiziert erst in der Korrekturfassung; das Produktregel-Labor ist eine Veranschaulichung der aus den Axiomen ableitbaren Formel, kein formaler Beweis dieser Fassung; keine physikalische Uhrenselektion oder Metrik-Aussage.</p></div>
</div></section>

<section><h2>Originalquelle und tatsächliche formale Abhängigkeiten</h2><div class="panel">
<h3>Slot-Konvention mit Zielzeile (byte-exakter Auszug, Zeilen 98–102)</h3>
<pre>@@HIGHLIGHT@@</pre>
<h3>Vollständige Originaldatei projekte (197 Zeilen, byte-exakt; eigen/ssz byte-identisch)</h3>
<button id="copy-proof" type="button">Lean-Quelltext kopieren</button> <span id="copy-status" class="small"></span>
<pre id="lean-proof">@@SOURCE@@</pre>
</div>
<div class="panel"><h3>Tatsächliche formale Abhängigkeiten (Kernel-Pin-Record, Abgleich via Excerpt nachgewiesen)</h3>
<table><tr><th>Feld</th><th>Wert</th></tr>
<tr><td>name / module / kind</td><td><code>TotDeriv.a4</code> · <code>E067B2A3Derivative</code> · <code>def</code></td></tr>
<tr><td>elaboratedType</td><td><code>Real → Real → Real</code></td></tr>
<tr><td>typeDeps (direkt, Typ)</td><td><code>Real</code></td></tr>
<tr><td>proofDeps (direkt, elaborierter Wertterm)</td><td><ul>@@PROOF_DEPS@@</ul></td></tr>
<tr><td>axioms (transitive Hülle)</td><td>@@AXIOMS@@ — kein sorryAx</td></tr></table>
<p class="small muted"><strong>Exporter-Semantik:</strong> <code>typeDeps</code>/<code>proofDeps</code> sind die direkten Konstanten von Typ bzw. elaboriertem Wertterm; <code>axioms</code> ist die transitive Hülle. <strong>Note zu <code>TotDeriv.a1._proof_1</code>:</strong> auto-generiertes OfNat-Literal-2-Hilfslemma (Typ <code>(1+1).AtLeastTwo</code>), zuerst benötigt im Rumpf von <code>a1</code>, modulweit geteilt — <strong>keine fachliche Abhängigkeit von a1</strong>. Der Definitionsrumpf von <code>a4</code> ist laut byte-identischer Quellzeile 100 wörtlich <code>fun F q =&gt; F * q / 2</code>; der Kernel-Record enthält kein Wertterm-Feld.</p>
<p class="small muted">Links: <a href="../data/proof-atlas/kernel-exports/totderiv_a4.jsonl">Kernel-Pin</a> · <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/receipt.json">Evidenz-Receipt</a> (Receipt-SHA-256 <code>@@RECEIPT_SHA@@</code>) · <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/minimal-excerpt-compile-E067B2A3Derivative.log">Excerpt-Compile-Log</a> · <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/minimal-excerpt-kernel-export.raw.log">Excerpt-Kernel-Export (Rohlog)</a> · <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/axiom-probe-excerpt-a4.log">Excerpt-Axiom-Probe</a> · <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/whole-file-compile-attempt-E067B2A3Derivative.log">Gesamtdatei-Versuch (Exit 1)</a> · <a href="../data/proof-atlas/evidence/a3closed_eigenssz_3195a7bc_b5b44c4/receipt.json">Querscheck-Referenz (Einheit a3closed-1122fca9d3)</a>.</p></div>
</section>

<section><div class="panel"><h3>Verifikation</h3>
<table><tr><th>Prüfung</th><th>Ergebnis und Beleg</th></tr>
<tr><td>Frischer Gesamtdatei-Compile-Versuch</td><td>Exit 1 am Repo-HEAD zur Evidenz <code>@@REPO_HEAD@@</code> (Datei seither byte-identisch, aktueller HEAD <code>@@CURRENT_HEAD@@</code>) mit <code>-DwarningAsError=true</code>: exakt 9 Taktik-Fehler (Zeilen 78/80/88/116/128/131/151/168/186), keiner auf den Slot-Definitionszeilen 98–102; Log-SHA-256 <code>@@FULLFILE_LOG_SHA@@</code>. Querscheck mit der 2g-Evidenz (byte-identische eigen/ssz-Datei bei b5b44c4): identische Fehlerzeilen (Receipt-SHA <code>@@CROSS_REF_SHA@@</code>).</td></tr>
<tr><td>Minimal-Excerpt-Compile</td><td>Exit 0 mit <code>-DwarningAsError=true</code> (Zeilen 1, 21–28, 98–100, 189 als Modul <code>E067B2A3Derivative</code>); olean-SHA-256 <code>@@EXCERPT_OLEAN_SHA@@</code>; Log-SHA-256 <code>@@EXCERPT_LOG_SHA@@</code> (Empty-Digest; das leere Log allein ist kein positiver Exit-Nachweis). Exit-Codes und Hashes frisch reproduziert: <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/reproduction/reproduction.json">Report</a>. Ehrlich: kein Ersatz für den Gesamt-Compile.</td></tr>
<tr><td>Kernel-Export + Pin-Vergleich</td><td>Export auf dem Excerpt-Olean (<code>@@RECORD_COUNT@@</code> Records, trustLevel 0 gemäß Exporter <code>scripts/export_kernel_deps.lean</code> Z. 117; Log-SHA <code>@@EXPORT_LOG_SHA@@</code>): Record <code>TotDeriv.a4</code> <strong>deep-JSON-gleich</strong> mit dem Pin <code>totderiv_a4.jsonl</code> (SHA-256 <code>@@PIN_SHA@@</code>) aus dem Ganzdatei-Export der Korrekturfassung. Nachgewiesen ist nur dieser deklarationsbezogene Recordabgleich; der Record enthält kein Wertterm-Feld. eigen/ssz ist über die byte-identische Quelldatei abgedeckt. Clean-room-Reproduktion: <a href="../data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/reproduction/reproduction.json">Report</a>, SHA-256 <code>@@REPRODUCTION_SHA@@</code>.</td></tr>
<tr><td>Deklarations-Axiom-Probe</td><td>Frisch auf dem Excerpt, nur <code>TotDeriv.a4</code> (Ziel voran): Exit 0, nur Standardaxiome, kein sorryAx; Log-SHA-256 <code>@@PROBE_LOG_SHA@@</code> (byte-identisch mit dem Korrektur-Probe-Log).</td></tr>
<tr><td>Deklarationszeilen-Abgleich</td><td>a4-Zeile in allen drei Fassungen byte-identisch (Zeilen-SHA-256 <code>@@DECL_LINE_SHA@@</code>); Zeilen: projekte 100, eigen/ssz 100, Korrektur 99; projekte == eigen/ssz byte-identisch (frisch assertiert).</td></tr>
<tr><td>Head-Bewegung</td><td>Queue-Pin-Commit <code>b5b44c4</code>; Repo-HEAD zur Evidenz <code>@@REPO_HEAD@@</code> (paralleler RH_A11-Forschungscommit), inzwischen <code>@@CURRENT_HEAD@@</code>; gepinnte Dateien byte-identisch (git diff + Content-Hashes frisch verifiziert); Compiles/Proben am Evidenz-HEAD.</td></tr>
<tr><td>Unabhängige Reviews und Integritätsaudit</td><td>Drei Read-only-Reviews (Mathematik, methodische Fitness und Acht-Prinzipien-Audit) sowie eine frisch ausgeführte Clean-room-Reproduktion; Review-Dokument: <a href="../data/proof-atlas/review/totderiv-a4-projekte.md">data/proof-atlas/review/totderiv-a4-projekte.md</a>. Verbindliche Kriterien: <a href="../docs/SCIENTIFIC_INTEGRITY.md">docs/SCIENTIFIC_INTEGRITY.md</a>. Eine externe Drittprüfung wird nicht behauptet.</td></tr>
<tr><td>QA</td><td>Versioniertes QA-Skript <a href="../scripts/qa_totderiv_a4_projekte_page.py">scripts/qa_totderiv_a4_projekte_page.py</a> (lokale und öffentliche Checks inkl. Browser; Reports versioniert unter <code>data/proof-atlas/qa/</code>).</td></tr></table>
<p class="small muted">Quellrevision: Queue-Pin <code>b5b44c41028742449ac9ce5bdf80b3219718f2b6</code> · Evidenz am Repo-HEAD <code>@@REPO_HEAD@@</code> (Dateien byte-identisch bis <code>@@CURRENT_HEAD@@</code>) · Portal-Seite generiert aus der byte-exakten Originalquelle · Stand der Evidenz: Receipt <code>a4_projekte_3195a7bc_b5b44c4</code>.</p></div></section>
</main>
<script>
@@INLINE_JS@@
</script>
</body></html>
"""

INLINE_JS = r"""(function(){
  'use strict';
  function $(id){return document.getElementById(id);}
  function num(id){return Number($(id).value);}
  function fmt(x){
    if (!isFinite(x)) return String(x);
    return (Math.round(x * 1024) / 1024).toString();
  }
  function vals(){
    var F=num('F'), q=num('q'), r=num('r'), DF=num('DF'), Dq=num('Dq');
    var a4=F*q/2;
    var Da4=(DF*q + F*Dq)/2;
    var beitragA3=-r*a4;
    var beitragClosed=q*(-r*F/2);
    return {F:F,q:q,r:r,DF:DF,Dq:Dq,a4:a4,Da4:Da4,beitragA3:beitragA3,beitragClosed:beitragClosed,
            diff:beitragA3-beitragClosed};
  }
  function renderExplorer(){
    var v=vals();
    $('slot-calc').textContent =
      'a4(F,q) = F*q/2 = (' + fmt(v.F) + ')*(' + fmt(v.q) + ')/2 = ' + fmt(v.a4) + '\n' +
      'Beitrag in a3: -r*a4 = -(' + fmt(v.r) + ')*(' + fmt(v.a4) + ') = ' + fmt(v.beitragA3) + '\n' +
      'Entsprechung in a3closed: q*(-r*F/2) = ' + fmt(v.beitragClosed) + '\n' +
      'Differenz = ' + fmt(v.diff) + (v.diff === 0 ? '  (exakt 0: dyadische Werte, float64-exakt)' : '');
    renderContour(v);
    renderPrule(v);
    renderStepCalc(currentStep);
  }
  function renderContour(v){
    var svg=$('contour-svg');
    while(svg.firstChild){svg.removeChild(svg.firstChild);}
    var NS='http://www.w3.org/2000/svg';
    function el(name,attrs){var e=document.createElementNS(NS,name);for(var k in attrs){e.setAttribute(k,attrs[k]);}return e;}
    svg.appendChild(el('rect',{x:0,y:0,width:'100%',height:'100%',class:'plot-background'}));
    var W=640,H=420,pad=40;
    var pw=W-2*pad, ph=H-2*pad;
    var lo=-5, hi=5;
    function X(F){return pad+(F-lo)/(hi-lo)*pw;}
    function Y(q){return pad+ph-(q-lo)/(hi-lo)*ph;}
    var N=32, cw=pw/N, ch=ph/N;
    var maxAbs=0.5;
    for(var i=0;i<N;i++){
      for(var j=0;j<N;j++){
        var F=lo+(hi-lo)*(i+0.5)/N, q=lo+(hi-lo)*(j+0.5)/N;
        maxAbs=Math.max(maxAbs,Math.abs(F*q/2));
      }
    }
    for(var i2=0;i2<N;i2++){
      for(var j2=0;j2<N;j2++){
        var F2=lo+(hi-lo)*(i2+0.5)/N, q2=lo+(hi-lo)*(j2+0.5)/N;
        var val=F2*q2/2;
        var t=Math.min(1,Math.abs(val)/maxAbs);
        var fill = val>0 ? 'rgba(59,130,246,'+(0.12+0.75*t)+')'
                 : val<0 ? 'rgba(239,68,68,'+(0.12+0.75*t)+')'
                 : 'rgba(136,136,136,0.25)';
        svg.appendChild(el('rect',{x:X(lo+(hi-lo)*i2/N),y:Y(lo+(hi-lo)*(j2+1)/N),
          width:cw+0.5,height:ch+0.5,fill:fill}));
      }
    }
    svg.appendChild(el('line',{x1:pad,y1:Y(0),x2:W-pad,y2:Y(0),stroke:'#888','stroke-width':1}));
    svg.appendChild(el('line',{x1:X(0),y1:pad,x2:X(0),y2:H-pad,stroke:'#888','stroke-width':1}));
    function hyperbola(c){
      var d='';
      var started=false;
      for(var k=0;k<=200;k++){
        var F=lo+(hi-lo)*k/200;
        if(Math.abs(F)<0.35){started=false;continue;}
        var q=c/F;
        if(q<lo||q>hi){started=false;continue;}
        d+=(started?'L':'M')+X(F).toFixed(2)+' '+Y(q).toFixed(2)+' ';
        started=true;
      }
      return d;
    }
    svg.appendChild(el('path',{d:hyperbola(2),fill:'none',stroke:'#1d4ed8','stroke-width':2,'stroke-dasharray':'5 4'}));
    svg.appendChild(el('path',{d:hyperbola(-2),fill:'none',stroke:'#b91c1c','stroke-width':2,'stroke-dasharray':'5 4'}));
    svg.appendChild(el('circle',{cx:X(v.F),cy:Y(v.q),r:7,fill:'#111',stroke:'#fff','stroke-width':2}));
    var t1=el('text',{x:pad+6,y:pad+16,'font-size':12,fill:'#1d4ed8'});
    t1.textContent='Niveaulinie a4=+1 (F*q=2)';
    svg.appendChild(t1);
    var t2=el('text',{x:pad+6,y:pad+32,'font-size':12,fill:'#b91c1c'});
    t2.textContent='Niveaulinie a4=-1 (F*q=-2)';
    svg.appendChild(t2);
    var t3=el('text',{x:W-pad-70,y:H-14,'font-size':12,fill:'#555'});
    t3.textContent='F (horizontal), q (vertikal)';
    svg.appendChild(t3);
    $('contour-note').textContent='Aktuell F='+fmt(v.F)+', q='+fmt(v.q)+': a4='+fmt(v.a4)+
      (v.a4>0?' (positiv, Quadrant I/III)':v.a4<0?' (negativ, Quadrant II/IV)':' (null, auf dem Achsenkreuz)')+'.';
  }
  function renderPrule(v){
    $('prule-calc').textContent =
      'Werte: F='+fmt(v.F)+', q='+fmt(v.q)+'; Ableitungen: DF='+fmt(v.DF)+', Dq='+fmt(v.Dq)+'\n' +
      'D(a4) = (DF*q + F*Dq)/2 = (('+fmt(v.DF)+')*('+fmt(v.q)+') + ('+fmt(v.F)+')*('+fmt(v.Dq)+'))/2 = '+fmt(v.Da4)+'\n' +
      '(aus den TotDeriv-Axiomen + a4-Definition ableitbar; analog deriv_scale_q2 (3195a7bc: Z. 122-131, dort fehlerhaft; bewiesen in der Korrekturfassung Z. 120-128); deriv_a3_prule (3195a7bc: Z. 135-153) wendet hmul auf r*a4 an — in dieser Fassung sorryAx-admittiert (Fehlerrecovery-#print im Ganzdatei-Log), verifiziert erst in der Korrekturfassung (dort Z. 131-155))';
  }
  var currentStep=0;
  function renderStepCalc(idx){
    var v=vals();
    var out='';
    if(idx===0){
      out='Schritt 1 — Definition mit aktuellen Werten:\na4(F,q) = F*q/2 = ('+fmt(v.F)+')*('+fmt(v.q)+')/2 = '+fmt(v.a4);
    } else if(idx===1){
      out='Schritt 2 — Slot-Kontext:\na4(F,q) = '+fmt(v.a4)+' (F-q-Slot); a1(r,q) = -r^2*q/2 mit r='+fmt(v.r)+' = '+fmt(-v.r*v.r*v.q/2)+'\na3 = -p*a1/2 - r*a4 (p frei); a4 geht mit Radialfaktor r='+fmt(v.r)+' ein.';
    } else if(idx===2){
      out='Schritt 3 — Beitrag in a3 vs. a3closed:\n-r*a4 = '+fmt(v.beitragA3)+'\nq*(-r*F/2) = '+fmt(v.beitragClosed)+'\nDifferenz = '+fmt(v.diff)+(v.diff===0?' (exakt 0: Ring-Identitaet a3_eq_closed)':'');
    } else if(idx===3){
      out='Schritt 4 — Produktregel-Form (aus TotDeriv-Axiomen ableitbar; 3195a7bc: deriv_a3_prule sorryAx-admittiert):\nD(a4) = (DF*q + F*Dq)/2 = (('+fmt(v.DF)+')*('+fmt(v.q)+') + ('+fmt(v.F)+')*('+fmt(v.Dq)+'))/2 = '+fmt(v.Da4);
    } else {
      out='Schritt 5 — Kernel-Fakten:\na4(aktuelle Werte) = '+fmt(v.a4)+'\nkind=def, Typ Real→Real→Real, Axiome nur propext/Classical.choice/Quot.sound (transitiv); Ganzdatei DIESER Fassung kompiliert NICHT (Exit 1, 9 Taktik-Fehler); Deklaration elaboriert fehlerfrei (Minimal-Excerpt Exit 0); A4-Recordabgleich nachgewiesen (Excerpt-Deep-Equal mit Pin; nur dieser Record, kein Wertterm-Feld).';
    }
    $('step-calc').textContent=out;
  }
  function bindSlider(id){ $(id).addEventListener('input',renderExplorer); }
  ['F','q','r','DF','Dq'].forEach(bindSlider);
  var player=document.querySelector('.proof-player');
  if(player){
    player.addEventListener('proofstep',function(ev){
      currentStep=ev.detail.index;
      renderStepCalc(currentStep);
    });
  }
  $('copy-proof').onclick=async function(){
    var status=$('copy-status');
    try{
      await navigator.clipboard.writeText($('lean-proof').textContent);
      status.textContent='Kopiert.';
    }catch(e){
      status.textContent='Kopieren nicht verfügbar.';
    }
  };
  renderExplorer();
})();
"""

page = (TEMPLATE
        .replace('@@REPO_HEAD@@', REPO_HEAD[:7] + '…')
        .replace('@@CURRENT_HEAD@@', CURRENT_HEAD[:7] + '…')
        .replace('@@FULLFILE_LOG_SHA@@', FULLFILE_LOG_SHA)
        .replace('@@CROSS_REF_SHA@@', CROSS_REF_SHA[:12] + '…')
        .replace('@@EXCERPT_OLEAN_SHA@@', EXCERPT_OLEAN_SHA)
        .replace('@@EXCERPT_LOG_SHA@@', EXCERPT_LOG_SHA)
        .replace('@@EXPORT_LOG_SHA@@', EXPORT_LOG_SHA)
        .replace('@@PROBE_LOG_SHA@@', PROBE_LOG_SHA)
        .replace('@@PIN_SHA@@', PIN_SHA)
        .replace('@@RECEIPT_SHA@@', RECEIPT_SHA)
        .replace('@@REPRODUCTION_SHA@@', REPRODUCTION_SHA)
        .replace('@@ADDENDUM_SHA@@', ADDENDUM_SHA)
        .replace('@@EXCERPT_SOURCE_SHA@@', EXCERPT_SOURCE_SHA)
        .replace('@@DECL_LINE_SHA@@', DECL_LINE_SHA[:12] + '…')
        .replace('@@RECORD_COUNT@@', str(RECORD_COUNT))
        .replace('@@EXAMPLE_ROWS@@', EXAMPLE_ROWS_HTML)
        .replace('@@HIGHLIGHT@@', HIGHLIGHT_HTML)
        .replace('@@LATEX@@', LATEX)
        .replace('@@SOURCE@@', SOURCE_HTML)
        .replace('@@PROOF_DEPS@@', PROOF_DEPS_HTML)
        .replace('@@AXIOMS@@', AXIOMS_HTML)
        .replace('@@INLINE_JS@@', INLINE_JS))

assert '@@' not in page, 'unresolved placeholder'
page = migrate_html(page, ROOT, OUT)
OUT.write_text(page, encoding='utf-8')
print('WROTE', OUT, len(page.encode('utf-8')), 'bytes')
print('SHA256', hashlib.sha256(page.encode('utf-8')).hexdigest())

text = OUT.read_text(encoding='utf-8')
m = re.search(r'<script>\n(.*?)\n</script>', text, re.DOTALL)
assert m, 'inline script not found'
js_path = PORTAL / '.qa-output' / 'a4-projekte-inline-check.js'
js_path.parent.mkdir(parents=True, exist_ok=True)
js_path.write_text(m.group(1), encoding='utf-8')
proc = subprocess.run(['node', '--check', str(js_path)], capture_output=True, text=True)
assert proc.returncode == 0, proc.stderr
print('NODE_CHECK_OK')

for pat, what in [(r'/[h]ome/', 'abs home'), (r'/[t]mp/', 'abs tmp'), (r'/[r]oot/', 'abs root')]:
    assert not re.search(pat, text), what
bad = [ch for ch in text if ord(ch) == 0x00AD
       or 0x0400 <= ord(ch) <= 0x04FF
       or 0x3040 <= ord(ch) <= 0x30FF
       or 0x4E00 <= ord(ch) <= 0x9FFF
       or 0xAC00 <= ord(ch) <= 0xD7AF]
assert not bad, [hex(ord(c)) for c in bad[:5]]
print('PRIVACY_SCAN_OK')

for needle in ['id="theorem-detail"', 'id="proof-player"', 'id="visualization"',
               'id="slot-calc"', 'id="contour-svg"', 'id="prule-calc"', 'id="step-calc"',
               'id="lean-proof"', 'class="proof-player"', 'id="copy-proof"',
               TARGET, UNIT, SISTER_EIGEN, SISTER_KORREKTUR,
               'GESAMTDATEI KOMPILIERT NICHT', 'EXCERPT-ANSATZ',
               'sorryAx-admittiert']:
    assert needle in text, needle
m_latex = re.search(r'<details><summary>Exakte LaTeX-Quelle</summary><pre>(.*?)</pre></details>',
                    text, re.DOTALL)
assert m_latex, 'LaTeX block missing'
latex_block = html.unescape(m_latex.group(1))
assert '\\\\' not in latex_block, 'double backslash in LaTeX block'
assert '\\frac' in latex_block
print('LATEX_CHECK_OK')
assert text.count('<article class="step') == 5, text.count('<article class="step')
assert SIGNATURE in text
m2 = re.search(r'<pre id="lean-proof">(.*?)</pre>', text, re.DOTALL)
assert m2
assert html.unescape(m2.group(1)) == src_text, 'source embed not byte-exact'
assert text.count('<p class="muted">Individuelle Definitionsseite') == 1, 'duplicate header paragraph'
print('STRUCTURE_OK steps=5 source_byte_exact=True')
print('PAGE_SHA256', hashlib.sha256(text.encode('utf-8')).hexdigest())
