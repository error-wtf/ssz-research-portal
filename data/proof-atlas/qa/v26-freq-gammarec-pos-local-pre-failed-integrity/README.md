# Bewusst erhaltener fehlgeschlagener Pre-Lauf — gammarec_pos-cfb1586c10

Stand: 2026-12-22T13:56:08.262000+00:00
Ergebnis: **161/162**, `ok=false` (`report.json`, SHA-256
`3890480bf8665c979c6aaf96c8a1e3ba61740b107781cb3f8995852eb26a1715`).

Einziger failed Check: Queue war nicht 13/14, weil der Integritätsaudit
`invalid-resolution-P08` meldete. Ursache waren unmaskierte Kommas im CSV-Feld
`required-action`, die die Spalte `resolution` verschoben. Der Bericht bleibt als
Negativbefund versioniert. Korrigiert wurde nur das CSV-Quoting; Review- und
Goldset-Hashes wurden aktualisiert, Audit und Ingest wiederholt. Der anschließende
Lauf in `v26-freq-gammarec-pos-local/` ist 162/162 grün. Mathematik, Ziel-Pin und
Fixed Inputs wurden nicht geändert.
