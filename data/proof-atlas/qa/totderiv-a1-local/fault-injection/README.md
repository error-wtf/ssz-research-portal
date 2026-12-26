# Fault-Injection-Negativnachweis für `scripts/qa_totderiv_a1_page.py`

**Zweck:** empirischer Beleg, dass die QA die Kernmathematik der Seite tatsächlich prüft und dass ein fehlschlagender Check das Protokoll nicht mehr verliert (incrementelles `_write_report`).

**Durchführung (2026-12-22, read-only gegenüber dem Repo):** Eine Kopie von `proofs/totderiv-a1.html` wurde unter `/tmp/sab/proofs/` mit sabotierter a1-Formel abgelegt (`-r*r*q/3` statt `-r*r*q/2` in `slots()`), über einen temporären lokalen HTTP-Server (Port 46066) ausgeliefert und die QA dagegen laufen lassen. Repo-Dateien wurden nicht verändert; die Sabotage-Kopie und der temporäre Server wurden danach entfernt.

**Ergebnis:** `report-sabotated-a1-formula.json` — die QA bricht mit exit 1 ab beim Check #29 `default a1 matches exact rational reference` (Browser zeigt −5,333333333333 statt exakt −8), `ok=false`, `failure`-Feld gesetzt, alle 29 bis dahin ausgeführten Checks protokolliert. Der Report überlebt den Abbruch dank incrementellem Schreiben.

Der Negativnachweis wurde auf Anregung des Code-Review-Follow-ups (Turn 2) versioniert, damit er review-bar bleibt.
