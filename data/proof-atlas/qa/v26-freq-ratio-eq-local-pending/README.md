# Lokale vollständige QA im pending-Modus — ratio_eq-a440f61fa6

Stand: 2026-12-22T14:46:02.842000+00:00
Base: http://127.0.0.1:37891
Modus: `local` (ausdrücklich pending, kein verified-Status vor diesem Lauf).

Ergebnis: **165/165 Checks PASS** (`report.json`, SHA-256
`58c97c791b194b9c0d52aaf64b27071b313377b2a9d7e8de8c3a548c52593ca1`).
Keine Konsolen-, Seiten- oder Response-Fehler.

Geprüft wurden unabhängige exakte Mathematik, Ziel-Pin 19/199 und zwei
Reproduktionsläufe, 17 echte Lean-Negativkontrollen in zwei Läufen,
Historien-Snapshots, pending-Kuration, HTTP-Verfügbarkeit aller Artefakte sowie
Desktop/Mobile, alle acht rationalen Presets, beide Rechenwege, f₀-/u-Slider,
Proof Player mit fünf Schritten und overflow-freie Mobile-Darstellung.
Screenshots: `desktop.png`, `mobile.png`.

Der erste Lauf blieb bei 163/165. Ein absoluter Float-Vergleich war bei u=10⁶
zu streng und der HTTP-Pfad erwartete `0bf3722…` statt des tatsächlichen
`HEAD…`-Snapshots. Bericht und Screenshots bleiben unter
`../v26-freq-ratio-eq-local-pending-failed-tolerance-history/` erhalten.
Korrigiert wurden nur die QA-Toleranz auf 10⁻⁹ und der Dateipfad; Seite,
Mathematik, Fixed Inputs und Evidenz blieben unverändert.

Erst nach diesem Lauf und dem unabhängigen Review-Ergebnis dürfen Review/Kuration
auf verified gesetzt und Ingest/Pre-QA gestartet werden. Die pending-Hashes in
`content-hashes.json` bleiben als historischer Prozessstand erhalten. Öffentliche
Pre-/Post-QA ist nicht erfolgt.
