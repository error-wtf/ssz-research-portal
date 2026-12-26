# Finale lokale pending-QA nach der betaRec-Zeilenkorrektur — ratio_eq-a440f61fa6

Stand: 2026-12-22T15:31:09.391457+00:00
Base: `http://127.0.0.1:37891`
Modus: `local-pending-final`

Ergebnis: **165/165 Checks PASS** (`report.json`, SHA-256 `f273298371cc8603d4ff805789a89a8aaf235cf460892ed6f6677628b51ca8f7`). Keine Konsolen-, Seiten- oder Response-Fehler.

Die Seite ist f175fafe02aea687370957a8b0476f9a04b23f618fd12cf9d1240f6cfdc66660. Dieser Lauf erfolgte vor Turn 2 und vor der finalen Coordinator-Statusänderung. `content-hashes.json` pinnt deshalb ausdrücklich die damals servierten pending-Review-/Goldset-/Kurations-Hashes; die späteren finalen Pins stehen im finalen Review-Dokument und Kurationsdatensatz. Turn 2 prüfte den Report-Hash und die aktuelle Seite read-only nach.

Geprüft wurden unabhängige exakte Mathematik, Ziel-Pin 19/199 und zwei Reproduktionsläufe, 17 echte Lean-Negativkontrollen in zwei Läufen, Historien-Snapshots, Kuration/Queue-Modus, HTTP-Verfügbarkeit aller Artefakte sowie Desktop/Mobile, alle acht rationalen Presets, beide Rechenwege, f₀-/u-Slider, Proof Player mit fünf Schritten und overflow-freie Mobile-Darstellung. Screenshots: `desktop.png`, `mobile.png`. Die zugehörigen Bytes und Hashes stehen in `content-hashes.json`.

Frühere Läufe bleiben unter `../v26-freq-ratio-eq-local-pending/`, `../v26-freq-ratio-eq-local-pending-failed-tolerance-history/` und ggf. `../v26-freq-ratio-eq-local-pending-final/` erhalten. Öffentliche Pre-/Post-QA ist in diesem lokalen Evidence-Verzeichnis nicht enthalten.
