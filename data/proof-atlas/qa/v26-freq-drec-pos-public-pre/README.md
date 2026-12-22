# Öffentliche Pre-Evidence-QA — drec_pos-fca6caf990

Stand: 2026-12-22T14:29:06.603000+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Modus: `pre` nach C1-Deployment, vor Registrierung von `publicEvidence`.

Deployment: Run `51082211908`, erfolgreich; `deployment.json` nennt Portal-Commit
`67148b84f2d29a1475ab2ce9fdc8613c8be662df` und `publishedAt=2026-12-22T14:27:44Z`.
Die unveränderte öffentliche Deployment-Antwort liegt in `deployment.json`.

Ergebnis: **174/174 Checks PASS** (`report.json`, SHA-256
`db63f8abc2ead1d240cee3768730ee3a51d229f8c7f8784d1bad1ec05bc34c8f`).
Keine Konsolen-, Seiten- oder Response-Fehler.

Die öffentlich ausgelieferte Seite ist byte-identisch zur lokalen Datei, SHA-256
`c9717b81c2f07fecf332aada0aa620d9655abfe047d744c1424181e90b3d7ffc`.
Geprüft wurden alle Mathematik-, Pin-, Reproduktions-, Negativkontroll-,
Historien- und HTTP-Artefakte sowie tatsächlich im Browser: Desktop und Mobile,
rationale und irrationale Presets, beide Rechenwege, f₀-/u-Slider, Proof Player,
offener Null-Endpunkt und der standardmäßig deaktivierte optionale Sister-Check.

Vor diesem Lauf war `publicEvidence=null` und die Queue stand auf 13/14 mit allein
offenem `publicly_reachable=false`. Erst dieses erfolgreiche öffentliche Ergebnis
wird jetzt in der Kuration registriert; Ingest 14/14 und C2 folgen. Die spätere
Post-QA nach C2 und die Bibliotheksprüfung bleiben separat zu führen.
