# Lokale vollständige QA im pending-Modus — drec_pos-fca6caf990

Stand: 2026-12-22T14:19:57.001000+00:00
Base: http://127.0.0.1:40557
Modus: `local` (ausdrücklich pending, kein verified-Status vor diesem Lauf).

Ergebnis: **174/174 Checks PASS** (`report.json`, SHA-256
`217871faccdabd663505fcd7cc5f51f3dea378997d7b9858a90cc448e33b4917`).
Keine Konsolen-, Seiten- oder Response-Fehler.

Geprüft wurden unabhängige exakte Mathematik, Ziel-Pin und zwei Reproduktionsläufe,
16 echte Lean-Negativkontrollen in zwei Läufen, Historien-Snapshots, pending-Kuration,
HTTP-Verfügbarkeit aller Artefakte sowie Desktop/Mobile, rationale und irrationale
Presets, beide Rechenwege, Slider, Proof Player, der standardmäßig deaktivierte
Sister-Check und overflow-freie Mobile-Darstellung. Screenshots: `desktop.png`, `mobile.png`.

Der erste Lauf blieb bei 173/174, weil die QA-Erwartung noch die Argumentreihenfolge
der Gamma-Vorlage enthielt. Bericht und Screenshots bleiben unter
`../v26-freq-drec-pos-local-pending-failed-source-order/` erhalten. Korrigiert wurde
ausschließlich die QA-Erwartung auf die tatsächliche Quellreihenfolge
`div_pos (by linarith [R.hf0]) (fSum_pos R)`; danach lief der vollständige Lauf erneut.

Erst nach diesem Lauf und dem unabhängigen Review-Ergebnis dürfen Review/Kuration auf
verified gesetzt und Ingest/Pre-QA gestartet werden. Die pending-Hashes in
`content-hashes.json` bleiben als historischer Prozessstand erhalten. Öffentliche
Pre-/Post-QA ist nicht erfolgt und wird nicht vorweggenommen.
