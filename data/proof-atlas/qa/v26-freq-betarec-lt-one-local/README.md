# Lokale QA — betarec_lt_one-02888e5f9e

Stand: 2026-12-22T13:04:01.761000+00:00
Base: http://127.0.0.1:33157 (vom System auf Port 0 zugewiesener freier Port)
Skript: scripts/qa_v26_freq_betarec_lt_one_page.py (Modus pre)

Ergebnis: **131/131 Checks PASS** gegen die lokal ausgelieferten Bytes
(report.json, SHA-256 3fbd2f1553eefa10d63db9e2388abb8d599eea90288f949172c5671f31e7db78),
keine Konsolen-, Seiten- oder Response-Fehler. Verifiziert wurden Pin/Reproduktion/Historie,
Curation 13/14 mit publicEvidence=null, HTTP 200 für Seite und sämtliche Evidence-/Review-Links,
byte-identische Seite, exakte rationale Beispiele und Abstandsidentitäten, u/f₀-Slider,
3-Schritt-Player sowie Mobile 390x844 ohne horizontalen Overflow. Screenshots: desktop.png,
mobile.png. content-hashes.json friert die geprüften Artefakt-Hashes ein.

**Fehlversuche offen dokumentiert:** Zwei vorherige Serverstarts auf Port 8000 und 8765
scheiterten, weil diese Ports bereits von anderen Prozessen belegt waren; die vorhandenen
Dienste lieferten 502 beziehungsweise 404. Diese Versuche sind keine Beweisläufe und es wurden
keine fremden Prozesse beendet. Erst der Start auf Port 0 mit zugewiesener Portnummer 33157
lieferte den oben gezählten vollständigen Lauf; der Server wurde danach gestoppt.

Öffentliche Pre-/Post-Deployment-QA steht noch aus und wird nicht aus diesem lokalen Lauf
abgeleitet.
