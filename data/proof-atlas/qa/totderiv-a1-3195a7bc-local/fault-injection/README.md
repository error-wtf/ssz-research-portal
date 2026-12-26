# Fault-Injection-Negativnachweise — QA `scripts/qa_totderiv_a1_3195a7bc_page.py`

Zwei Negativnachweise, dass die deklarationsspezifische QA tatsächlich prüft und
Fehler nicht stillschweigend durchlässt. Beide Läufe auf dem finalen Seitenstand
(SHA-256 `0416c179e1c13b2e87a10933f286f3bc8dc5cb0da6df6d60bb534eb4135a357e`).

## 1. Sabotierte a1-Formel (`report-sabotaged-a1-formula.json`)

Aufbau: Symlink-Klon des Portals unter `/tmp/faultinj-portal` (alle Einträge
symlinkt, nur `proofs/totderiv-a1-3195a7bc.html` als echte, sabotierte Datei),
eigener HTTP-Server auf Port 46066. Sabotage: Inline-JS-Formel
`const a1=-r*r*q/2` → `const a1=-r*r*q/3` (alle anderen Inhalte unverändert).

Ergebnis: **exit 1, ok=false**, failure `default a1 matches exact rational reference`
(Browser rechnet a1 = −16/3 ≈ −5,33 statt exakt −8), 44 Checks bis zum Fail-Fast
ausgeführt, Report incrementell persistiert. Die QA fängt die sabotierte Formel
also beim ersten mathematischen Referenzvergleich.

## 2. Unerwartete Exception außerhalb von `check()` (`report-unexpected-exception-goto.json`)

Aufbau: QA-Lauf gegen `http://127.0.0.1:9` (Port 9, ERR_UNSAFE_PORT) — `page.goto`
wirft vor dem ersten Browser-Check eine Exception außerhalb von `check()`.

Ergebnis: **exit 1, ok=false**, der `__main__`-Wrapper persistiert den Report mit
`failure: "unexpected Error: Page.goto: net::ERR_UNSAFE_PORT ..."` und den 15
statischen Checks, die vor der Browser-Phase ausgeführt wurden. Das Protokoll
ginge ohne den Wrapper verloren.

Beide Report-JSONs sind hier versioniert (die rohen stdout-Logs mit lokalen
Traceback-Pfaden werden bewusst nicht versioniert — Privacy; die Reports
enthalten keine absoluten Pfade). Die SHA-256-Pins stehen in `../content-hashes.json`.
