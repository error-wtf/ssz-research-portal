# Öffentliche Proofs-Bibliotheks-QA nach C2 — ratio_eq-a440f61fa6

Stand: 2026-12-22T15:38:21.347021+00:00
Base: `https://error-wtf.github.io/ssz-research-portal`

Ergebnis: **207/207 Checks PASS** (`report.json`, SHA-256 `f36aabc8a5aa55a3f869121b3a4112dccef13f90a611fec5880fb3670d5f9887`).
Die Browser-Walk sammelt **6909/6909 Deklarationen über 70/70 Seiten** ohne fehlende oder zusätzliche Zeilen. Der Kurationsindex enthält **39 Datensätze auf 35 HTML-Seiten**. Die ratio_eq-Seite, ihre Links und die Visualisierung sind integriert; `proofs.html` hat keine `MAX_RESULTS`-Kappung.

Für die Haupt-Browserlisten von `proofs.html` und Mobile gelten: **keine Konsolen-, Seiten- oder Response-Fehler**. Das Skript sammelt zusätzlich `samplePageErrors` auf sechs repräsentativen Bestandsseiten. Hier sind **9 Diagnosen** vorhanden: acht CSP-Hinweise auf `theory.html`/`evidence.html` und ein `metric.html`-Pageerror (`Cannot read properties of undefined (reading 'title')`). Diese Diagnosen sind nicht Teil der ratio_eq-Seite und nicht neu: Sie sind exakt gleich den neun Sample-Diagnosen im bereits versionierten dRec-Bibliotheksreport `02e0d0cfe117cb1c6ade8a96bde7d792fae9d9c8f78382938e5ec2a4c3727215`. Sie werden hier ausdrücklich als offener Bestandsbefund geführt, nicht als fehlerfreie Gesamtportal-Aussage und nicht als ratio_eq-Regression ausgegeben.

`deployment.json` ist die öffentlich gelesene C2-Metadatei. `content-hashes.json` pinnt den C2-Zustand vor der C3-Evidence-Aktualisierung. Screenshots: `proofs-library-desktop.png`, `proofs-library-mobile.png`.
