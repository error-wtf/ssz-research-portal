# Fault-Injection-Negativnachweis für `scripts/qa_e067b2a3radial_a1_page.py`

**Zweck:** empirischer Beleg, dass die QA die Kernmathematik der Seite tatsächlich prüft und dass ein fehlschlagender Check das Protokoll nicht verliert (incrementelles `_write_report` plus `__main__`-Wrapper für unerwartete Exceptions).

**Durchführung (2026-12-22, read-only gegenüber dem Repo):** Eine Kopie von `proofs/e067b2a3radial-a1.html` wurde unter `/tmp/sab2/proofs/` mit sabotierter q-Formel abgelegt (`Math.sqrt(fh)+1` statt `Math.sqrt(fh)` in `compute()`), über einen temporären lokalen HTTP-Server (Port 46066) ausgeliefert und die QA dagegen laufen lassen. Repo-Dateien wurden nicht verändert; die Sabotage-Kopie und der temporäre Server wurden danach entfernt.

**Ergebnis:** `report-sabotated-q-formula.json` — die QA bricht mit exit 1 ab beim Check `default slot q_r matches exact rational reference` (Browser zeigt 7,0 statt exakt 6), `ok=false`, `failure`-Feld gesetzt, alle 34 bis dahin ausgeführten Checks protokolliert. Der Report überlebt den Abbruch.

Zusaetzlich wurde waehrend der Entwicklung ein echter Parser-Bug von der QA selbst gefangen (die Zahlen-Regex las die „0" aus dem Erklaertext „0 < f(r)·h(r)" der n/a-Zeilen); der Parser wurde auf „nur erstes Token nach =" umgestellt und die n/a-Checks mit einem Zeilen-found-Flag (`has_line`) gegen falsch-grüne Ergebnisse bei fehlenden Zeilen abgesichert.

**Zweiter Negativnachweis ( __main__-Wrapper-Pfad):** `report-unexpected-exception-goto.json` — QA gegen eine nicht erreichbare Basis-URL (Port 9, ERR_UNSAFE_PORT): `Page.goto` wirft eine unerwartete Exception ausserhalb von check(); der __main__-Wrapper persistiert den Report mit ok=false, failure="unexpected Error: Page.goto: net::ERR_UNSAFE_PORT ..." und den 8 bis dahin ausgefuehrten Kernel-Record-Checks. Damit sind beide Abbruchpfade (check()-Fail-fast und unerwartete Exception) empirisch belegt.
