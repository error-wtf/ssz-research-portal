# Öffentliche Pre-QA für C1 `59b52fd`

- Portal-Commit: `59b52fd6f284d9f0798122814972a6f8739a3e50`.
- GitHub-Actions-Run: `51108428383`, Workflow `Deploy static portal to GitHub Pages`, Ergebnis `success`.
- Öffentliche `data/proof-atlas/deployment.json`: `portalCommit` exakt der C1-Commit, `publishedAt=2026-12-22T16:22:54Z`, SHA-256 `ab746ae301b3e56eace5ee6d7719942339b0681b2f486641ba49460538a3cff3`.
- Deploy-Job laut Actions-API abgeschlossen am `2026-12-22T16:23:31Z`; Run-Update `2026-12-22T16:23:34Z`.
- Öffentliche Seite: HTTP 200, 48.567 Bytes, SHA-256 `5aa9e47cbbb588e12b8e8d129b1dcacf1b5b126f03e9f4a0fec78ea62248da77`, byte-identisch zur lokalen C1-Datei.
- `report.json`: **235/235 PASS**, `public=true`, `expect=pre`, keine Konsolen-, Seiten- oder Response-Fehler; SHA-256 `6ae119eac442dcd61a84c8f95e1fac913e0ca4138799fbf0096be3c81f71193c`.
- Desktop-SHA-256 `adac25187d5db736bdbc73510efef5d2bb1bf87a77dad32d4e772e97ad33c16b`, Mobile-SHA-256 `33b27d0c16642c8629ac73fe36398fdff1f8b0d146c39534975a9ed3ade55136`; beide Screenshots sind byte-identisch mit den lokalen Pending-Delta- und Pre-Läufen.

Geprüft wurden tatsächliche öffentliche Browser-Interaktionen: acht exakte Presets, u/f₀-Slider, offene versus geschlossene Endpunkte, manuelle Gegenbeispiele und Totaldivisions-Scope, Drei-Schritt-Player sowie mobile Darstellung. Dieser Nachweis registriert die öffentliche Erreichbarkeit der C1-Seite; die Post-QA nach Registrierung von `publicEvidence` und der Bibliotheks-Walk bleiben separate spätere Schritte.
