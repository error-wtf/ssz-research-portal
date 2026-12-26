# Lokale Evidenz — Einheit `a1-cc72d70ee8` (TotDeriv.a1, eigen/ssz-Indexierung, geteilte Seite)

Deklaration: `TotDeriv.a1` (`noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2`),
indexiert aus `eigen/ssz/Mathverify/E067B2A3Derivative.lean:99` (SHA-256
`3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`).

**Einheitsbesonderheit:** Die Quelldatei ist per `cmp` **byte-identisch** mit der
projekte-Fassung der Schwester-Einheit `a1-3949f7f4d5`. Deshalb referenziert dieser
Datensatz die **geteilte** Forschungsseite `proofs/totderiv-a1-3195a7bc.html`
(SHA-256 `0416c179e1c13b2e87a10933f286f3bc8dc5cb0da6df6d60bb534eb4135a357e`,
öffentlich deployed) statt einer neuen Duplikatseite; die Seite dokumentiert beide
Pfade und beide Queue-Items ausdrücklich. Die Wiederverwendung wurde von zwei
unabhängigen Read-only-Reviewern geprüft und für tragfähig befunden
(`fitnessUrteil: "tragfaehig"`, `derivationVerified: true`; Details im
Review-Addendum `data/proof-atlas/review/totderiv-a1-3195a7bc-eigen-ssz.md`).

## Inhalt

- `binding-report.json`: Bericht des versionierten Skripts
  `scripts/verify_a1_cc72d70ee8_binding.py` — **40/41 Checks bestanden** zum
  Zeitpunkt der Ablage; der einzige offene Check ist `publicEvidence present`
  (wird in der Follow-up-Phase nach der öffentlichen Verifikation registriert und
  der Bericht dann erneut erzeugt). Geprüft: Byte-Identität (Hash + a1-Zeile),
  Deklarationsdaten gegen die echte Datei, Record-Binding (Hashes, Anker,
  Evidenz-Dateien und deren Pins), Seiten-Dokumentation beider Pfade/Items.
  Das Skript verwendet ausschließlich relative Pfade in seinen Ausgaben
  (ein erster Lauf mit absolutem Pfad im Check-Detail wurde von `check_secrets`
  gefangen und das Skript korrigiert).
- `qa-shared-page-local-report.json`: Frischwiederholung der bestehenden
  deklarationsspezifischen QA `scripts/qa_totderiv_a1_3195a7bc_page.py` auf der
  geteilten Seite — **165/165 Checks grün** lokal gegen `http://127.0.0.1:46065`.

Die öffentliche Verifikation (HTTP 200, byte-identischer Remote-Hash, öffentliche
QA-Wiederholung, Snapshots) ist in `data/proof-atlas/qa/public-<commit>/` versioniert
(Follow-up-Commit).
