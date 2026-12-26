# Unabhängiger Read-Only-Review (Turn 1) — `a_ramp-6b7a7389f5` / `RH.ChebyshevRamp.A_ramp`

- **Verdict:** `LOCAL_L0_FAIL` (formale Lean-/Kernel-/Evidenz-/Numerik-Basis vollständig sauber; **1× P1** auf der gerenderten Einzelseite blockiert die Freigabe, plus **2× P2** und **9× P3**)
- **derivationVerified:** `false` (gebunden an `proofs/chebyshev-ramp-a-ramp.html` SHA-256 `2f94dbcc597c550fbcbb5f783a5767eb681b8dfc0dd912fcf52c7b524eeb37ed`)
- **Reviewer:** `chebyshev-ramp-a-ramp-independent-review` (strikt read-only, keine externe Drittprüfung)

## Geprüfte Hashes (Turn 1)

- `ChebyshevRamp.lean` (Commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`): `119d01d22fe7bae88f6e788cdb873b5c194920e16d17ed62266aa4e8c012825d`
- Zielblock `ChebyshevRamp.lean:28-30` (133 Bytes): `26dfe7017df78ab9d49ab748d4c18dcd342442eab7c5d14e76082042de7eb71e`
- Einziger ändernder Commit: `cf0e4ba2155ecba87c202ce655167871d6298f5a`
- Pin `data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl`: `4baa18cd0e7e151f2c95af1294c168f0f3377c204f2d5f05b4347d030f5a00ce`
- `evidence-summary.json`: `8b5a70642f15b25cb59a9b721ba4a08e1baff8338e9858f998fee2da40d2fa4a`
- `source-record.json`: `fc60f78871b5fc4c36287d0056a7fffaa442faa56603b0a8dc396cb969d12c03`
- `history-verification.json`: `e75619921a258cce8ec64a089e428b050095be0d408d4dca88381d00f6837654`
- `reproduction-inputs.json`: `71e6209f540b3f465bb19e75f8ad7a10653a23685be74bc6cc499e98e62d9387`
- `negative-controls/reproduction-inputs.json`: `c27816030c4f55a6c32fe831d9bd8f6eabb53f56ffb7dccb2cad743f566af670`
- `official-run1/reproduction.json` == `official-run2/reproduction.json`: `45bdebc21992df72f30e10d1e888da56887361587cbf622e61d9f1e9532265f2`
- `official-run1/kernel-export.raw.log` == `official-run2/kernel-export.raw.log`: `66e1ae9ed57190a71736737520da9e489652d57230746b4030673957dd5751a2`
- `official-control-run1/reproduction.json` == `official-control-run2/reproduction.json`: `fbf09a27f743f54edc2ab5e98b577d37d6566f5c02d78942c3519aa1674bbed8`
- `integrity-reproduction.json`: `73a359f9b8ef02e798c24fa00c5076e0706f85a7c16d11e18bdcbc2dfe962c63`
- `numerical-references.json`: `f9b1c0e72bd9dcf35f1c1141a21f762db21f3964e6f2aae55e0c67451c11edfd`
- `scripts/reference_chebyshev_ramp_a_ramp.py`: `21322de031d1dc824f310b785d7f75c831d77cc6d2b3ba4f402cc6c1f3d56250`
- `proofs/chebyshev-ramp-a-ramp.html`: `2f94dbcc597c550fbcbb5f783a5767eb681b8dfc0dd912fcf52c7b524eeb37ed`
- `data/proof-atlas/qa/chebyshev-ramp-a-ramp-local-run-01/report.json` == `local-repeat-01/report.json`: `77f48e990c4ce75a1d5df9f27b21abda4d3e600b9378afed2c7ec269c535b16f`
- `scripts/qa_chebyshev_ramp_a_ramp_page.py`: `d6fedaf4dc5e682fb68f556e2b89762c00080326817ebeb5ed6eacacf082fbaf`
- `scripts/reproduce_chebyshev_ramp_a_ramp_unit.py`: `41a7fe45b31e88442b216f57bdbc3c4123898d5399c0af96a4093fa5f8033336`
- `scripts/reproduce_chebyshev_ramp_a_ramp_controls.py`: `2f2d4be2aa90ce9a415f91504e23c422d60c0cff0ea98835404faf6935ee0fd6`
- `scripts/export_kernel_deps.lean`: `7b4da2e0c0327d9ba270a383ef74f87705e5e3489d0e748d2f27a0478872ac68`
- `data/proof-atlas/review/chebyshev-ramp-a-ramp-pending.md`: `f955cff24648e5f3d8e82a7b4ba027e944cae34e2d99ddddc3c553ef3349a9cc`
- Quittung `quittung.json`: `6c34e772cd4261e9196633a200c56e699bbb40d778ddf2a3af7fe33ac0dcc9ca`
- Olean `ChebyshevRamp.olean`: `109157ad6aaa0b5e5cdfba2b06436b51ee04ce3bd0e53c5618ee3e8330c84463`

## Findings (mit Disposition)

- **P1 — Abgeschnittene Exponenten (`[:12]`) in `∫-Residuum` (9 Zellen) und `Knick-Res.` (2 Zellen):** `scripts/build_chebyshev_ramp_a_ramp_page.py:54,63` → `proofs/chebyshev-ramp-a-ramp.html:87-97,103,105`. Disposition: **BEHOBEN in Delta-Revision** via `Decimal`-Formatierung mit vollständigem Exponenten (`f"{Decimal(s):.3e}"`).
- **P2 — QA-Lücke (statische Tabellenwerte ungeprüft):** `scripts/qa_chebyshev_ramp_a_ramp_page.py:281-282`. Disposition: **BEHOBEN in Delta-Revision** (alle 19 `ref-row-*` und 6 `jump-row-*` Werte inkl. Exponenten gegen `numerical-references.json` geprüft).
- **P2 — Plot-Randfall `X = 0.5` (`#r-point` außerhalb der Skala):** `scripts/build_chebyshev_ramp_a_ramp_page.py:233-250`. Disposition: **BEHOBEN in Delta-Revision** (Plot-Punkt/Marker bei `X < 1` ausgeblendet, Achsenbereich explizit `[1, xMax]`).
- **P3 (9 Punkte):** (1) Rundung statt `[:12]` für `aAtN`/`continuityMaxDiff`/`slopeJump`; (2) Quittungs-SHA vs. Olean-SHA präzisiert; (3) „exakt“ → „direkt“ für IEEE-754 float64; (4) „keiner Mertens-Schätzung“ → „keine Mertens-Schätzung“; (5) „18 Punkte mit `X ≥ 1`“ statt „19“; (6) „ganzzahlige Stellen / potenzielle Sprungstellen“; (7) DE-Player-Schritt 6 & EN-Parität (alle 4 In-Modul-Konsumenten + 0 externe Lean-Konsumenten); (8) `<div class="table-wrap">` um Tabelle in Abschnitt 5; (9) Auflösungsvermerk in `process-incidents.md` §3. Disposition: **alle BEHOBEN in Delta-Revision.**

## Explizite Grenzen

- Nur `LOCAL_L0` geprüft; kein neuer Nanoda-Replay, keine externe Drittprüfung.
- Kein PNT-, Mertens-, `R_cheb`-Asymptotik-, RH-, M1/T09- oder SSZ-Abschluss.
