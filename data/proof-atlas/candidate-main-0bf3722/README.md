# Full-Tree Proof-Atlas-Kandidat — main `0bf3722`

Separater, revisionsgebundener Kandidatenindex für
`error-wtf/beweise@0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
**Dieser Kandidat ersetzt nicht den Produktionsindex und ist keine abgeschlossene
mathematische oder Portalabdeckung.** Die bestehenden Produktionsdateien unter
`data/proof-atlas/` wurden von diesem Lauf nicht überschrieben.

## Bestand und ID-Reconciliation

| Größe | Ergebnis |
|---|---:|
| Tracked Lean-Module im Kandidaten | 2.463 |
| Research-Kandidaten mit Deklarationsitems | 862 |
| Separat attribuierte externe Referenzmodule | 1.601 |
| Maskierte lexikalische Research-Deklarationen | 8.639 |
| Davon Theoreme/Lemmata | 6.859 |
| Externe lexikalische Vorkommen, nicht in Research-Domain-Bundles | 34.760 |
| Alte Produktions-IDs | 6.909 |
| Unverändert im Kandidaten erhaltene alte IDs | 6.901 |
| Alte IDs mit dokumentiertem Kommentar-/String-Ausschluss | 8 |
| Fehlende, unerklärte alte IDs | 0 |
| Neue Kandidaten-IDs | 1.738 |
| Bestehende Kurationsdatensätze mit identischem vollem Quellenhash | 41/41 |

`legacy-id-inventory.json` friert die alten ID-/Hash-Referenzen ein.
`id-reconciliation.json` rechnet alte, neue und ausgeschlossene IDs vollständig
gegeneinander. `legacy-exclusions.json` enthält 36 Ausschlüsse über den gesamten
Tracked-Baum: acht in Research-Kandidaten und 28 in externen Referenzen. Vier
weitere Legacy-ASCII-Präfixe wurden nicht ausgeschlossen, sondern als
ID-Aliase der tatsächlichen Unicode-Namen `mason₁`/`mason₂` erhalten.

Die acht Research-Ausschlüsse sind Regex-Treffer in Kommentaren/String-Masken,
keine still gelöschten Beweise. `RadialCoverCertificate.lean` besitzt ein nicht
geschlossenes Blockkommentar (`- /` statt `-/`), bleibt als Modul mit
`unclosedBlockComment=true` und null extrahierten Deklarationen sichtbar und hat
sechs einzeln protokollierte Legacy-Ausschlüsse.

## Extraktions- und Statusgrenzen

- Die Deklarationserkennung maskiert verschachtelte Kommentare und Strings,
  dedupliziert mehrzeilige Attribute an der Keyword-Position und erfasst unter
  anderem `example`, `axiom`, Unicode-Namen, Private Modifier und zusätzliche
  Deklarationsarten. Namespace-/Section-Tracking ist best-effort lexikalisch.
- Dies bleibt eine **Untergrenze**, kein Lean-Parser-, Elaborator- oder
  Environment-Vollständigkeitsnachweis. Generierte Deklarationen und Macros sind
  nicht global erfasst; `elaboratedCompleteTotal` und
  `verifiedOwnCompleteTotal` bleiben `null`.
- Research-Rolle und Verzeichnisname beweisen nicht die individuelle
  Urheberschaft. Die 467 Provenienzprüfungen aus der separaten Repository-
  Inventur bleiben offen.
- Ein Status wird nur aus einem Receipt mit exakt **Pfad + SHA-256** oder aus
  einem angrenzenden Log mit `ENDE 0` und `QUELLE == aktueller SHA-256`
  abgeleitet. 111 Stem-only-Treffer werden nicht auf den aktuellen Pfad
  übertragen. Nur 102 angrenzende Logs erfüllen die Hash-Bedingung.
- Modulstatus ist ausdrücklich `module-evidence-not-declaration-curation`.
  Axiomdaten werden nur bei exakter Log-Bindung und passendem vollen Namen
  übernommen. Stem-only oder veraltete Logs liefern keine Axiom-Evidenz.

Kandidaten-Statusvorkommen (keine Kurations- oder RH-Fortschrittsprozente):

| Status | Deklarationen |
|---|---:|
| `INDEXED` | 2.035 |
| `KERNEL_AUDITED` | 987 |
| `STRENG_NANODA` | 5.165 |
| `STRENG_FASSUNG` | 241 |
| `STRENG_DIAGNOSE` | 17 |
| `IDENTISCH_STRENG` | 15 |
| `VORLAGE_GEPRUEFT` | 147 |
| `KONTROLLE_BESTANDEN` | 3 |
| `OFFEN_ERWARTET_ROT` | 29 |

## Dateien

- `modules.json`: alle 2.463 Module, Hashes, Klassen, Maskierungszustand,
  Compile-Log-Bindung und exakte Receipt-IDs.
- `domains/*.json`: 8.639 Research-Kandidaten; keine externen Items.
- `legacy-id-inventory.json`: dauerhafte Referenz aller 6.909 alten IDs.
- `id-reconciliation.json`: vollständiger ID-/Kurationshash-Abgleich.
- `legacy-exclusions.json`: jeder Legacy-Ausschluss mit ID, Position und Grund.
- `manifest.json`, `coverage-audit.json`: getrennte Repository-, Research- und
  External-Bezugsgrößen.
- `validation.json`: sieben erfolgreiche Prüfgruppen, darunter elf Unit-,
  neun Integrations- und 13 Fresh-Artefaktvergleiche.
- `SHA256SUMS`: Prüfsummen aller versionierten Kandidatendateien.

## Reproduktion

Aus dem Portalrepository:

```bash
python3 -B scripts/test_build_proof_atlas.py
python3 -B scripts/test_proof_atlas_candidate.py
python3 -B scripts/check_source_coverage.py --check
python3 -B scripts/validate_proof_atlas_candidate.py
```

Der Fresh-Build erzeugt 13 Artefakte byte-identisch; bei `manifest.json` und
`coverage-audit.json` wird nur das Erzeugungsdatum vor dem JSON-Vergleich
entfernt. Der Legacy-Lauf meldet weiterhin `SOURCE_COVERAGE CURRENT`, 6.909 →
6.909 Deklarationen und null hinzugefügte/entfernte/geänderte Bestands-IDs.

Offen bleiben die Provenienzprüfung, vollständige elaborierte Environment-
Inventur, mathematische Review jeder Deklaration, individuelle Herleitungen und
Visualisierungen, Proof Player, native Portal-Migration und öffentliche
functionale Prüfung. Durch diesen Kandidaten wird keine Deklaration als
kuratiert oder vollständig abgeschlossen gezählt.
