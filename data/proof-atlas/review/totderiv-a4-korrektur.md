# Review-Dokument — Einheit a4-0d6546b1a1

**Gegenstand:** TotDeriv.a4, Korrekturfassung `forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean` (SHA-256 `7d005c8948c1d7ace968862b60d2a80481004121db257f4c82dfaacb8a1771ca`, 203 Zeilen, Zeile 99), beweise@b5b44c4.
**Seite:** `proofs/totderiv-a4-korrektur.html` (SHA-256 `2c887ce14a60382d610df4f527642898fb0e1e82b6ec32bad0cee8fdec4e210b`).
**Evidenz:** `data/proof-atlas/evidence/a4_korrektur_7d005c89_b5b44c4/` (Receipt-SHA-256 `daec6c42daf8fbe1524d0c8ea556576d9d3b4beee7f0e3b122400da0e4be3df8`), Kernel-Pin `data/proof-atlas/kernel-exports/totderiv_a4.jsonl` (SHA-256 `be871493d6784e86a6928d3881e3fd3a3bf0bc6ef24f4d97b025bd54e677a729`).

## 1. Unabhängige Reviews (Read-only-Subagenten, keine Hash-Nachrechnung — policy-blockiert)

### 1.1 a4-korrektur-math-review — Urteil: PASS (1 Hinweis)
Verifiziert gegen die Originalquelle: Ziel-Deklaration wörtlich (Zeile 99); alle Zeilennummern (a1=98, a4=99, a3=100, a3closed=101, a3_eq_closed=104–106, deriv_a3_prule=131–155, Beweis 135–155, Slot-Kommentar=97); Player-Zitate Originalquelltext inkl. Kleinschreibung; Bilinear-Explorer-Mathematik korrekt (Niveaulinien a4=±1 ⟺ F·q=±2, Vorzeichenquadranten, Bilinearität, Dyadik float64-exakt); Beispieltabelle nachgerechnet korrekt; Schritt-3-Identität −r·a4 = q·(−r·F/2) korrekt; **keine Übertreibung** (keine Record-Gleichheit über Fassungen für a4, Physik als nicht formalisiert markiert, kein RH-Bezug). Hinweis: Die Formel D(a4)=(DF·q+F·Dq)/2 wird in `deriv_a3_prule` (131–155) **nicht wörtlich expandiert** — dort bleibt `T.D (a4 F q)` unexpandiert (Produktregel wird auf `r·a4` via h2, Zeilen 137–138, angewandt); die Expansion folgt aus den TotDeriv-Axiomen plus a4-Definition, analog in `deriv_scale_q2` (120–127) bewiesen. Die Seite soll die Formel als „aus den Axiomen ableitbar / Labor-Instanziierung" attribuieren statt als „in 131–155 verwendet".

### 1.2 a4-korrektur-fitness-review — Urteil: PASS (7 Hinweise, keine Blocker)
Konsistent verifiziert: Seite ↔ Receipt (Exit 0, olean `cb7d7390…`, Log `7c9542bd…`, Probe `a88df1dc…`, Pin `be871493…`, Modul-Receipt `303e304e…`); Byte-Identität mit dem a3closed-Compile als Reproduktion (nicht Doppelzählung) korrekt gerahmt; Zeilenangaben in der eingebetteten Quelle nachgezählt korrekt; Modul-Fakten ehrlich referenziert; keine Record-Gleichheit über Fassungen für a4 behauptet; Namenskollision transparent; Domain-Index bestätigt eigen/ssz a4 in Zeile 100 mit gleicher Signatur. Hinweise: (1) Review-Dokument fehlte noch (prozessual erwartet, wird vor Builder-Lauf angelegt; Builder-Assert wirkt als Gate); (2) Log-Datei-SHAs wurden gehasht, aber nicht gegen die Receipt-Felder assertiert; (3) Pin-SHA nicht gegen `receipt.kernelPin.sha256` assertiert; (4) die Byte-Identitäts-Behauptung zum 2i-Compile wurde im Builder nicht verifiziert; (5) auf der Seite zitierter Receipt-SHA / Zeilen-SHA nicht gegen die tatsächlichen Werte geprüft; (6) QA-Wording „Ergebnisse im Receipt des Kurationsdatensatzes" ohne entsprechendes Record-Feld; (7) Badge führt STRENG_NANODA ohne sofortige Provenienz.

## 2. Abarbeitung aller Hinweise (Koordinator, deterministisch verifiziert)

| # | Hinweis | Maßnahme | Verifikation |
|---|---------|----------|--------------|
| M1 | D(a4)-Attribuierung ungenau | Seite an 7 Stellen korrigiert: Formel jetzt als „aus den TotDeriv-Axiomen (hmul, div_two) plus a4-Definition ableitbar, analog in deriv_scale_q2 (120–127) bewiesen" attribuiert; deriv_a3_prule (131–155) wendet hmul auf r·a4 an (h2, 137–138), T.D (a4 F q) bleibt unexpandiert; Labor als Instanziierung deklariert. Record-Builder (derivation Schritt 4, explanation) entsprechend | Generator-Lauf, Seite SHA `2c887ce1…`; Quell-Gegenprobe: deriv_scale_q2 Z. 120–127 (h2: D(r·F/2)=(Dr·F+r·DF)/2 via div_two+hmul), deriv_a3_prule h2 Z. 137–138 |
| F1 | Review-Dokument fehlte | Dieses Dokument angelegt (vor Builder-Lauf; Builder assertiert Existenz) | Builder-Lauf |
| F2 | Log-SHAs nicht gegen Receipt assertiert | Builder assertiert jetzt: sha(Compile-Log) == receipt.freshWholeFileCompile.logSha256; sha(Probe-Log) == receipt.declarationAxiomProbe.logSha256 | Builder-Lauf |
| F3 | Pin-SHA nicht gegen Receipt assertiert | Builder assertiert sha(KERNEL_REL) == receipt.kernelPin.sha256 | Builder-Lauf |
| F4 | Byte-Identität mit 2i-Compile ungesichert | Builder assertiert jetzt: a4-Compile-Log byte-identisch mit 2i-Compile-Log (read_bytes-Vergleich); receipt-oleanSha256 == 2i-oleanSha256; receipt-logSha256 == 2i-logSha256 | Builder-Lauf |
| F5 | Seiten-Zitate ungeprüft | Builder assertiert jetzt: tatsächlicher Receipt-SHA, Zeilen-SHA-Präfix und Pin-SHA erscheinen im Seitentext | Builder-Lauf |
| F6 | QA-Wording ohne Record-Feld | Seite umformuliert: „Reports versioniert unter data/proof-atlas/qa/" (statt „Ergebnisse im Receipt des Kurationsdatensatzes") | Generator-Lauf |
| F7 | Badge ohne STRENG_NANODA-Provenienz | Badge/Titel jetzt: „STRENG_NANODA (Modul-Fakt, referenziert)" bzw. „…als Modul-Fakt referenziert"; Provenienz im Versionsstatus-Panel | Generator-Lauf |

## 3. Deterministische Koordinator-Checks

- Quell-Pins: SHA-256 `7d005c89…`, 203 Zeilen, Signatur Zeile 99, Nachbarzeilen a1=98/a3=100/a3closed=101 — im Evidenz-Skript, Generator und Record-Builder assertiert.
- Deklarationszeile byte-identisch über alle drei Fassungen (Zeilen-SHA `86539368…`; Zeilen 99/100/100; eigen/ssz == projekte byte-identisch, Korrektur != eigen) — im Evidenz-Skript assertiert.
- Kernel-Pin: Record per exaktem FullName aus dem 2i-Ganzdatei-Export (72 Records) extrahiert, deep-JSON-Vergleich assertiert; Pin-Format byte-identisch zum Muster totderiv_a3closed.jsonl (Serialisierungs-Assert); kind=def, Typ ℝ→ℝ→ℝ, Axiome nur Standard; proofDeps mit a1._proof_1 (OfNat-Helper, keine fachliche Abhängigkeit) und ohne fachliche Slot-Abhängigkeiten.
- Frisch-Compile: Exit 0 mit `-DwarningAsError=true`, Paket-Pins frisch gegen die 2i-`packageRevisions` (Quittung `6c34e772…`) per git rev-parse verifiziert; Log-SHA `7c9542bd…` und olean `cb7d7390…` byte-identisch mit dem 2i-Compile (deterministische Reproduktion). Deklarations-Probe: Exit 0, nur Standardaxiome, kein sorryAx, Ziel voran.
- Labor-Mathematik: Node-Gegenrechnung (5 dyadische Fälle): a4=F·q/2, D(a4)=(DF·q+F·Dq)/2, Beitrags-Identität −r·a4 == q·(−r·F/2) mit diff exakt 0 — alle OK; float64-Exaktheit begründet (dyadische Slider, Nenner ≤ 32).
- Generator-Checks: NODE_CHECK_OK, PRIVACY_SCAN_OK, LATEX_CHECK_OK, STRUCTURE_OK steps=5 source_byte_exact=True; Seiten-SHA `2c887ce1…` (38696+ Bytes).

## 4. Ergebnis

Beide Reviews PASS; alle Hinweise (1 math, 7 fitness) abgearbeitet und deterministisch verifiziert. Keine offenen Befunde; keine Übertreibung auf der Seite (keine Record-Gleichheit über Fassungen für a4, keine physikalischen Aussagen, Modul-Fakten ehrlich referenziert statt doppelt erhoben).

**Status: verified** (Reviewer: a4-korrektur-math-review + a4-korrektur-fitness-review, Read-only-Subagenten; deterministische Abschlussprüfungen durch den Koordinator, siehe Abschnitt 3).
