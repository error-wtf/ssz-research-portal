# Öffentliche Post-QA für C2 `7069900`

- Portal-Commit: `706990087c4cb21af3a23a235643ae57f6d45d74`.
- GitHub-Actions-Run: `51108948223`, Ergebnis `success`; Deploy-Job abgeschlossen `2026-12-22T16:26:02Z`, Run-Update `16:26:05Z`.
- Öffentliche `deployment.json`: `publishedAt=2026-12-22T16:25:16Z`, `portalCommit` exakt C2, SHA-256 `1ad8c63266df1c927fbe9f4dbb81e8845fbf79735671e125ba339f85336c83af`.
- Seite und Kurationsdatensatz sind öffentlich HTTP 200 und byte-identisch zu C2. Seite: 48.567 Bytes, SHA-256 `5aa9e47cbbb588e12b8e8d129b1dcacf1b5b126f03e9f4a0fec78ea62248da77`; Kuration: 12.019 Bytes, SHA-256 `8cffb43a2621757901e88a36d0a81fcb2a427aa93c929f5300cc32daa8ae4ff3`.
- `report.json`: **237/237 PASS**, `public=true`, `expect=post`, einschließlich ausgelieferter Kuration und konsistentem `publicEvidence`; keine Konsolen-, Seiten- oder Response-Fehler. Report-SHA-256 `4780b6dfded4c665bd89d14718c529121f48efb6273413a9e2bdde7bf8adacc4`.
- Desktop-SHA-256 `adac25187d5db736bdbc73510efef5d2bb1bf87a77dad32d4e772e97ad33c16b`, Mobile-SHA-256 `33b27d0c16642c8629ac73fe36398fdff1f8b0d146c39534975a9ed3ade55136`; byte-identisch mit den vorherigen lokalen und öffentlichen Läufen.

Die Interaktionen umfassen exakte Presets, Slider, Ioo/Icc-Endpunkte, Gegenbeispiele, Totaldivisions-Scope, Player und Mobile. Finale Repeat-Evidenz nach diesem C2-Stand wird separat versioniert.
