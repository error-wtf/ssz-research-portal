# Review `a4-2fa23dbcce` — `TotDeriv.a4` (eigen/ssz)

Stand: 2026-12-22. Queue-Pin: `b5b44c41028742449ac9ce5bdf80b3219718f2b6`.
Aktueller Quellen-HEAD bei Review und Source-Sync:
`0bf3722a4e9bb07344f3b615fa00cf148182b36c`.

## 1. Individueller Gegenstand und Transfergrenze

Dieses Item indexiert `TotDeriv.a4` aus
`eigen/ssz/Mathverify/E067B2A3Derivative.lean:100`:

```lean
noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2
```

Die Datei ist frisch per Byte-Vergleich und SHA-256 identisch mit
`projekte/mathverify/Mathverify/E067B2A3Derivative.lean`: beide 6.714 Bytes,
SHA-256 `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`.
Deshalb gelten die deklarationsbezogenen Aussagen der projekte-Schwester
`a4-2ec5c2e4eb` auch hier. Das ist **kein frischer Compile, Kernel-Export,
Nanoda-Replay oder Clean-room-Lauf der eigen/ssz-Datei**. Das historische
Receipt bleibt unverändert und nennt weiterhin seine eigene Unit und den
projekte-Pfad.

Die geteilte Seite `proofs/totderiv-a4.html` bleibt byte-unverändert bei
SHA-256 `5ac8084a386289e18e8559b94eacafe4849674d186fd7e6ae02feb89a107fa87`
und nennt beide Queue-Items und beide Quellpfade. Diese Schwester-Einheit
benötigt einen eigenen Datensatz, dieses eigene Review und eine eigene
öffentliche Evidenz; der öffentliche Nachweis der projekte-Einheit wird nicht
einfach als eigener Nachweis wiederverwendet.

## 2. Mathematischer Scope

Verifiziert werden nur:

1. die Definition `a4(F,q)=F·q/2`, total auf ℝ² und bilinear;
2. ihre Slot-Einbettung in `a3` und die intakte Ring-Identität
   `a3_eq_closed`;
3. die deklarationsbezogenen Kernel-/Axiom-Fakten für genau `TotDeriv.a4`;
4. die ausdrücklich genannten Status- und Evidenzgrenzen.

Das Produktregel-Labor und die Ableitungstheoreme dieser Fassung sind nicht
Gegenstand von `derivationVerified`. Der Kernel-Record enthält kein
Wertterm-Feld; der Definitionsrumpf stammt aus der Quellzeile. Es gibt keine
allgemeine Versionsunabhängigkeit, keine physikalische Uhrenselektion und
keine empirische Modellvalidierung.

## 3. Unabhängige Read-only-Gegenprüfung

Reviewer: `a4-sister-reviewer` (Explore-Konfiguration, read-only), danach
koordinatorische Frischprüfung. Das Review ist ein **L0-Hash-/Text-Audit**:
keine Lean-Ausführung, kein unabhängiger Nanoda-Replay und keine externe
Drittprüfung.

Der Reviewer rechnete unabhängig nach:

- Byte-Identität und SHA-256 beider Quelldateien sowie Zeile 100;
- Receipt-Unit `a4-2ec5c2e4eb` und projekte-Quellpfad;
- Kernel-Pin `be871493…` ohne `value`/`valueTerm`, nur `propext`,
  `Classical.choice`, `Quot.sound`;
- Reproduktion `7e7f4ec5…` mit `ok=true`, `recordEqualsPin=true`,
  `noSorryAx=true` und Compile/Export/Probe jeweils Exit 0;
- zwölf Artefakt-Hashes einschließlich Excerpt, Probe, Logs, Review und
  Goldset der projekte-Einheit;
- unveränderte geteilte Seite `5ac8084a…` mit beiden Items und Pfaden.

## 4. Befunde und Auflösung

| ID | Severity | Befund | Auflösung |
|---|---|---|---|
| S1 | P1 Prozess | Eine neue Kurations-Einheit benötigt eigene acht Prinzipienzeilen und ein eigenes Goldset vor `verified`. | Durch dieses Dokument und `totderiv-a4-eigen-ssz-principles.csv` geschlossen. |
| S2 | P2 Wortlaut | „Exakt drei sorryAx-Theoreme“ wäre dateiweit zu weit. `#print` zeigt sorryAx für `deriv_a3_prule`, `deriv_a3closed_explicit`, `deriv_forms_consistent`; `div_two`, `div_four`, `deriv_scale_q1`, `deriv_scale_q2` schlugen ebenfalls fehl. | Im Schwester-Datensatz und Goldset präzisiert. Die unveränderte geteilte Seite wird nicht nachträglich umgeschrieben; diese Review ist die versionierte Präzisierung. |
| S3 | P2 Evidenzstufe | Das unabhängige Review könnte als Lean-Replay missverstanden werden. | Ausdrücklich als L0-Hash-/Text-Audit bezeichnet; keine externe Drittprüfung und kein eigen/ssz-Eigenlauf behauptet. |

Keine offenen P0/P1-Befunde nach Erstellung dieser Review-Artefakte.

## 5. Acht verbindliche Prinzipien

Das maschinenlesbare Goldset ist
`data/proof-atlas/review/totderiv-a4-eigen-ssz-principles.csv`.

- **P01 Zero Fitting — PASS:** reine Definition, keine Beobachtungsdaten oder
  Parameteroptimierung; Laborregler bleiben Veranschaulichung.
- **P02 Anti-Circularity — PASS:** Evidenztransfer nur über die unabhängig
  nachgerechnete Byte-Identität, nicht über eine vorgetäuschte eigene Messung.
- **P03 Independent Derivation — PASS:** Definition und Rumpf aus der
  gepinnten Quellzeile; Record-Felder davon getrennt attribuiert.
- **P04 Fixed-Input Validation — PASS:** Queue-Pin, Quellen-/Artefakt-Hashes,
  Toolchain, Paketrevisionen und Akzeptanzkriterien sind versioniert fixiert.
- **P05 Predictive Validation — JUDGMENT/not-applicable:** reine Mathematik,
  kein empirisches Modell; daraus wird keine Vorhersage oder empirische
  Bestätigung abgeleitet.
- **P06 No Post-hoc Adjustment — PASS:** Seite und historische Belege bleiben
  byte-unverändert; die P2-Präzisierung ist eine neue sichtbare Revision.
- **P07 Independent Verification — PASS:** unabhängige Hash-Nachrechnung und
  koordinierte Frischprüfung; geteilte Clean-room-Reproduktion mit positiven
  Exit-Codes. Evidenzstufe und fehlende eigene Läufe bleiben benannt.
- **P08 Falsification First — PASS:** Gesamtdatei Exit 1 mit neun Fehlern und
  differenzierter sorryAx-/Helper-Status bleiben sichtbar.

## 6. Urteil und offene Veröffentlichung

`derivationVerified=true` ist innerhalb des oben begrenzten Scopes tragfähig.
`publicEvidence` bleibt zunächst `null`. Erst nach einem tatsächlichen
öffentlichen HTTP-/Content-Hash-Nachweis für diese Schwester-Einheit darf
dieses Feld gesetzt und das Queue-Item auf 14/14 vollständig gestellt werden.
