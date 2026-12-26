# Unabhängiger Review — gammarec_pos-cfb1586c10

**Status dieses Dokuments: VERIFIED nach Turn-2-Freigabe und vollständiger lokaler pending-QA 162/162; Turn-3-Nachprüfung der finalen Hashes vor C1.**
Stand: 2026-12-22T13:54:37.830Z. Reviewer: `v26-gammarec-pos-reviewer` (Explore, read-only L0).
Die Turn-2-Auflage zur tatsächlichen QA ist durch den versionierten lokalen Lauf erfüllt. Öffentliche Pre-/Post-QA bleibt ausstehend und wird nicht vorweggenommen.

## 1. Methode und Grenzen

Der Reviewer konnte keine Shell ausführen. Er las Dateien und implementierte SHA-256 in TypeScript selbst (gegen `sha256("abc")` validiert). Er hat **keinen** Lean-Compile, **keinen** Browser-/QA-Lauf und keine Git-Objekte selbst ausgeführt oder gelesen. Compile-/Exit-Code-Angaben und Olean-Hashes sind daher Coordinator-Artefakt-Claims, keine vom Reviewer reproduzierten Ereignisse. Die Git-Herkunft der Historien-Snapshots bleibt ebenso Coordinator-Evidenz; ihre Textinhalte und Hashes kann der Reviewer unabhängig nachrechnen. Eine externe Drittprüfung liegt nicht vor.

## 2. Turn 1 — tatsächlicher Ausgangsbefund

| Prüfung | Ergebnis | Kern |
|---|---|---|
| R1 Mathematik | PASS | Zeilen 89–91 exakt; `div_pos` mit positivem Zähler und Nenner; kein Zyklus. |
| R2 Formale Evidenz | PASS mit Ausführungsgrenze | Pin, 8/153 Deps, Axiome, zwei byte-identische Läufe und Hashes selbst nachgerechnet. |
| R3 Seite | PASS mit Auflagen | Inhalt und f₀<0-Unterscheidung korrekt; falscher Zeilenverweis und Prozesslinks. |
| R4 Anti-Fitting/Anti-Zirkularität | PASS | Keine AM-GM-Prämisse, Beispiele unabhängig nachgerechnet. |
| R5 QA-Design | PASS mit Befunden | Tautologischer Semantik-Check, fehlende Kuration, Queue-Lookup zu verbessern. |
| R6 Scope/Historie | PASS mit Herkunftsgrenze | HEAD und Scope korrekt; alte Git-Objekte nicht unabhängig lesbar. |

Keine P0/P1. Befunde:

- **F1/P2:** `gammaRec_eq_div` fälschlich Zeilen 82–84 statt 80–82.
- **F2/P2:** Review, Goldset, Kuration und vollständige QA fehlten; Review-Badge und Links noch ohne Artefakte.
- **F3/P2:** Inhalte von e033990/2dc7467 für den Reviewer nicht unabhängig aus Git lesbar.
- **F4/P2:** tautologischer `0.0 == 0.0`-Check, fehlende Kuration und unrobustes Queue-`next`.
- **F5/P3:** Tippfehler „presente“.
- **F6/P3:** bei zwei Totalisierungs-Gegenbeispielen fehlte die ausdrückliche Nennung von hfMinus/hprod.

## 3. Coordinator-Korrekturen und Turn 2

Korrigiert wurden F1 (80–82), F5 („gezeigte“) und F6 (hfMinus/hprod ausdrücklich). F4 wurde nicht durch einen weiteren Python-Scheincheck, sondern durch echte Lean-Negativkontrollen behoben; das Queue-Lookup verwendet jetzt `next(..., None)`, einen eigenen Präsenzcheck und ein Assert.

Turn 2 rechnete die damals aktuellen Bytes selbst nach und bestätigte:

- Seite damals `eccb535972aa966d061a3a1e8d7c57527a34ec994d0cebb2ac2bb87f049efae6` (51.980 Bytes),
- Builder `6a921d928bf439ce7d74caffd4be4999566874f56132b704647ed9585d0a54a0`,
- damalige QA `a5957fd2df3b374cd1ff540fb632ae91a2a66386e279aecd2f357bf16383ca25`,
- Historie `d73b238f28ffbc024663c1da212ff99868b65ddce8b390d791ca4bdd1e8985c6`,
- NegativeControls `399961a1ff1d5b6c846f372a4527982a7024dda6af084eecad8af4ea43da4366`,
- Control-Report `34227cf2216c805f363cedab61bc05d59683b12262c0e26627e54e8017a167d7`,
- Control-Inputs `311c6b13d45c58d66aa416903b57bd0c3d2169ddda84c26e18eaf920bd09e054`,
- Control-Runner `c161b39bb85d3cbd71e94d3a124024a76ab9dcc2e2b4bde41f369ebc1dd5f3e0`.

F1/F3/F4/F5/F6 wurden an diesen Bytes als erledigt bestätigt; keine neuen P0/P1 oder inhaltlichen Fehler. F2 blieb bewusst offen. Turn 2 erteilte eine **Freigabe mit Auflagen, nicht `verified`**.

## 4. Negative Controls und fehlgeschlagener erster Versuch

Unter `data/proof-atlas/evidence/v26_freq_gammarec_pos_b64ceaa0_0bf3722/negative-controls/` liegen 13 benannte `theorem`-Deklarationen zu `Real.sqrt(-2)=0`, totalisierter Division, negativer Summe und der negativen-f₀-Unterscheidung. Der Coordinator kompilierte sie in zwei frischen Läufen; die Reports sind byte-identisch, 13/13 Axiomzeilen ohne `sorryAx`, Exit 0/0/0. Der Reviewer prüfte Aussagen, Namen, Textartefakte und Hashes, nicht die Lean-Ausführung selbst.

Der erste Versuch mit benannten `example`-Bindern scheiterte an `inferBinderTypeFailed` und bleibt unter `failed-run1-example-syntax/compile.log` sichtbar. Control-Inputs Revision 2 dokumentieren vorherigen Hash und Grund; geändert wurde nur `example`→`theorem`. Zielquelle, Ziel-Pin und Ziel-Fixed-Inputs blieben unverändert.

## 5. Historie

`history-verification.json` und drei ungekürzte Snapshots unter `history/` wurden vom Reviewer hash- und blockweise nachgerechnet. Zeilen 89–91 sind in allen Snapshots 120 Bytes mit Block-SHA `59de39f210a04aa1e6a3c12178419ef9ae4a93dbc7d98a689421504b6c8b64fc`. Die Snapshots machen Inhalt und Hashes unabhängig prüfbar; ihre Herkunft aus den Git-Objekten bleibt Coordinator-Evidenz.

## 6. Geschlossene Auflage F2 und nächster öffentlicher Schritt

Für den pending-Lauf wurde die QA um einen ausdrücklichen `local`-Modus ergänzt (SHA `3a512a85a031be3b0269be58cebaedf17af87cc803d5803ebeb7bcb36cf01371`). Sie prüfte zunächst den ausdrücklichen pending-Zustand und danach sämtliche Mathematik-, Artefakt-, HTTP- und Browser-Anforderungen.

**Ergebnis: 162/162 Checks PASS**, ohne Konsolen-, Seiten- oder Response-Fehler. Versioniert unter `data/proof-atlas/qa/v26-freq-gammarec-pos-local-pending/`; Report-SHA `e6074aeabe33dbc9c12f0189973c00c7ae361a3d26b2dc67e25d270976ec23f9`, Content-Hashes-SHA `dc0a9a3bbf6846d991e8d94b8f6f0e299c81bf721766ef7a0f8d6ac7204c9711`. Damit ist **F2-full-local-QA geschlossen**. Review/Kuration sind auf `verified` gesetzt; Ingest auf 13/14 und die offizielle Pre-QA folgen. Turn 3 prüft die finalen Hashes vor C1. Öffentliche Pre-/Post-QA wird nicht vorweggenommen.

**Prozesskorrektur vor erfolgreichem Ingest:** Der erste Pre-Lauf blieb mit 161/162 am Check `pre-deploy queue 13/14 only publicly_reachable open` stehen; die Ursache war der vorgeschaltete Integritätsaudit-Fehler `invalid-resolution-P08`, weil unmaskierte Kommas im CSV-Feld `required-action` die Spalte `resolution` verschoben. Der Fehlbericht bleibt unter `data/proof-atlas/qa/v26-freq-gammarec-pos-local-pre-failed-integrity/` erhalten. Korrigiert wurde ausschließlich das CSV-Quoting; Review- und Goldset-Hashes wurden neu gepinnt, Audit und Ingest wiederholt. Mathematik, Ziel-Pin und Fixed Inputs blieben unverändert.

Optional, nicht blockierend: Der Builder pinnt die Control-Hashes nicht zusätzlich; die versionierte QA pinnt sie jedoch und schlägt bei Abweichungen fehl.

## 7. Wissenschaftlicher Scope

Reine formale Positivitätsaussage im `RecipDoppler`-Kontext. Keine physikalische Uhrenselektion, Messanordnung, empirische Bestätigung, allgemeine Hypothesenunabhängigkeit, Nanoda-Replay oder externe Drittprüfung. `one_le_gammaRec` und `dRec_pos` sind keine direkten proofDeps und keine Prämissen. Die negative-f₀-Darstellung ist ein Gegenbeispiel zur Rewrite-Formel außerhalb hf0, nicht zur ursprünglichen Positivität bei positiven Frequenzen.
