# Superseded Pre-Review-Bytes

Diese Kopien bewahren den Stand vor den Review-Korrekturen F2 und F4. Die Einheit war zu diesem Zeitpunkt weder committed noch öffentlich veröffentlicht. `manifest.json` pinnt Originalpfad, archivierten Pfad, Bytezahl und SHA-256 jeder Datei.

- Der unabhängige Turn-1-Review meldete zunächst einen Raw-Log-Hash-Mismatch. Turn 2 zog ihn ausdrücklich zurück: Der Reviewer hatte eine auf 58.417 Bytes gekappte Leseausgabe gehasht. Die vollständigen 248.140-Byte-Logs mit 162 Records und `KERNEL_EXPORT_END 162` haben in beiden Läufen sowie in der Fixed-Input-Basis tatsächlich SHA-256 `dc8583ef28a3e417b3b8137acfe87df977832c6ed99fcbdd07e80f52d5457729`.
- F2 führte direkte QA-Vergleiche der vollständigen Raw-Logs gegen Reports, Receipt und Fixed-Input-Basis ein.
- F4 ersetzt mehrdeutige dateiebene Historien-Booleans durch getrennte Angaben für Zielblock und Gesamtdatei. Dadurch ändern sich Historien- und Receipt-Hash sowie die davon abhängigen Builder-, Seiten-, QA- und Kurations-Pins.
- Der frühere lokale Browser-Lauf mit 229/229 bleibt separat unter `data/proof-atlas/qa/v26-freq-betarec-mem-icc-local-pending/` erhalten. Er wird nicht als QA der späteren Bytes ausgegeben.

Diese Archivierung ist Coordinator-Evidenz zur transparenten P06-Dokumentation, keine nachträgliche Änderung der formalen Zielquelle, Fixed Inputs, Pin oder offiziellen Reproduktionsläufe.
