# Unabhängiger Read-Only-Review — Delta-Turn 2 (`a_ramp-6b7a7389f5` / `RH.ChebyshevRamp.A_ramp`)

- **Verdict:** `LOCAL_L0_PASS_DELTA_CONFIRMED`
- **derivationVerified:** `true` (gebunden an die neue Seite `proofs/chebyshev-ramp-a-ramp.html` SHA-256 `ba22f1fb4afa5084a80119f813faa734bb5ea00ee8f4dcaa7ed6b5113b2f42ca` und die unveränderte formale Evidenz / Pin `4baa18cd0e7e151f2c95af1294c168f0f3377c204f2d5f05b4347d030f5a00ce`)
- **Modus:** strikt read-only (keine Dateien verändert)
- **Vorheriges Review (preserviert):** `data/proof-atlas/review/chebyshev-ramp-a-ramp.md` (Turn 1 `LOCAL_L0_FAIL`, `derivationVerified: false`, gebunden an alte Seite `2f94dbcc597c550fbcbb5f783a5767eb681b8dfc0dd912fcf52c7b524eeb37ed`, Datei-SHA `18a3fa13faa27fb70bb64a5ace22697b234de95b5d7189a8e9d5bfa1521056b4`)

---

## 1. Geprüfte Hashes (wörtlich, eigenständig verifiziert)

- **Alte Seite (Turn 1, abgelöst):** `2f94dbcc597c550fbcbb5f783a5767eb681b8dfc0dd912fcf52c7b524eeb37ed`
- **Neue Seite (Turn 2):** `proofs/chebyshev-ramp-a-ramp.html` — `ba22f1fb4afa5084a80119f813faa734bb5ea00ee8f4dcaa7ed6b5113b2f42ca` (38.246 Bytes)
- **Page-QA (Turn 2, byte-identisch, 258/258 OK):**
  - `data/proof-atlas/qa/chebyshev-ramp-a-ramp-local-run-02/report.json` — `77b5084ff2457b960c31b02a7cba88be41508c4af3fb4cc138c47bc597ecda2b` (33.899 Bytes)
  - `data/proof-atlas/qa/chebyshev-ramp-a-ramp-local-repeat-02/report.json` — `77b5084ff2457b960c31b02a7cba88be41508c4af3fb4cc138c47bc597ecda2b`
- **Page-QA (Turn 1, preserviert):** `data/proof-atlas/qa/chebyshev-ramp-a-ramp-local-run-01/report.json` — `77f48e990c4ce75a1d5df9f27b21abda4d3e600b9378afed2c7ec269c535b16f`
- **Atlas-QA (10/10 OK):** `data/proof-atlas/qa/chebyshev-ramp-a-ramp-atlas-local-03/report.json` — `036ca354025cf31514580cec47afbc2d1590595aefa7286e556ef72428dbc7ef`
- **Kernel-Pin (unverändert):** `data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl` — `4baa18cd0e7e151f2c95af1294c168f0f3377c204f2d5f05b4347d030f5a00ce`
- **Official Run 1 (unverändert, == Run 2):** `data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/official-run1/reproduction.json` — `45bdebc21992df72f30e10d1e888da56887361587cbf622e61d9f1e9532265f2`
- **Official Control Run 1 (unverändert):** `data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/official-control-run1/reproduction.json` — `fbf09a27f743f54edc2ab5e98b577d37d6566f5c02d78942c3519aa1674bbed8`
- **Evidence-Summary (unverändert):** `data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/evidence-summary.json` — `8b5a70642f15b25cb59a9b721ba4a08e1baff8338e9858f998fee2da40d2fa4a`
- **Numerik-Referenzen (unverändert):** `data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/numerical-references.json` — `f9b1c0e72bd9dcf35f1c1141a21f762db21f3964e6f2aae55e0c67451c11edfd`
- **Pending-Placeholder (unverändert):** `data/proof-atlas/review/chebyshev-ramp-a-ramp-pending.md` — `f955cff24648e5f3d8e82a7b4ba027e944cae34e2d99ddddc3c553ef3349a9cc`
- **Aktualisierte Skripte:**
  - `scripts/build_chebyshev_ramp_a_ramp_page.py` — `fe50d4134629197777d8d7387f11749ae2227290aad0db914903d8afdec1cb72`
  - `scripts/qa_chebyshev_ramp_a_ramp_page.py` — `208db44e24a2314e76a83243c05283938032ce9836e084c868170fd6b139e84c`

---

## 2. Bestätigung aller behobenen Turn-1-Findings

1. **P1 (Exponenten-Abschneidung `[:12]`):** **BESTÄTIGT BEHOBEN.** `fmt_sci` (`Decimal`, `f"{d:.3e}"`, `build_chebyshev_ramp_a_ramp_page.py:43-49`) erhält alle Exponenten vollständig. Eigenständig gegen `numerical-references.json` geprüft:
   - `ref-row-0` (`X=0.5`): `—`; Null-Zeilen: `0.0`
   - Alle 9 nicht-null `∫-Residuum`-Zellen exakt korrekt gerundet inkl. Exponent: `-7.779e-62` (`X=7`), `7.779e-62` (`X=9`), `1.556e-61` (`X=15.5`), `-1.556e-61` (`X=20`), `-1.556e-61` (`X=30`), `3.112e-61` (`X=50`), `6.223e-61` (`X=100`), `-9.335e-61` (`X=200`), `-3.734e-60` (`X=500`) — passt zur Bildunterschrift `3,7·10⁻⁶⁰` (`ref_issues: []`).
   - Beide nicht-null `Knick-Res.`-Zellen exakt korrekt gerundet inkl. Exponent: `-1.945e-62` (`n=5`), `6.077e-63` (`n=9`).
2. **P2 (QA-Lücke statische Tabellen):** **BESTÄTIGT BEHOBEN.** `scripts/qa_chebyshev_ramp_a_ramp_page.py:283-303,329-334` parst und verifiziert numerisch alle 19 `ref-row-*` `∫-Residuum`-Zellen (`abs < 1e-55`, `rel_tol=1e-2`), alle 6 `jump-row-*` gerundeten Werte + `Knick-Res.`-Exponenten sowie die ausgeblendeten Plot-Marker bei `X=0.5`. `local-run-02` == `local-repeat-02` (258/258 OK, `failed: []`, `pageSha256 == ba22f1fb…`).
3. **P2 (Plot-Randfall `X = 0.5`):** **BESTÄTIGT BEHOBEN.** `proofs/chebyshev-ramp-a-ramp.html:219-225,228,235` setzt `visibility="hidden"` auf `#x-marker-a`, `#a-point`, `#x-marker-r`, `#r-point` für `cur.x < 1` (und zurück auf `visible` für `cur.x >= 1`) mit explizitem Hinweis `(X<1 außerhalb Plotbereich)` in beiden Plot-Labels sowie in DE (`:55`) und EN (`:164`).
4. **P3 (1–9):** **ALLE 9 BESTÄTIGT BEHOBEN.**
   - (1) `fmt_dec` rundet sauber auf 10 Dezimalstellen (`aAtN`, `slopeJump`) bzw. `4e` für `< 1e-4` (`continuityMaxDiff`: `1.7328e-5` .. `9.6690e-6`) — exakt gegen `Decimal` geprüft.
   - (2) Olean-SHA (`109157ad…`) vs. Quittungs-SHA (`6c34e772…`) präzisiert in HTML `:109` (DE), `:165` (EN) und `curation/a_ramp-6b7a7389f5.json:16`.
   - (3) „direkt in IEEE-754-Doppelpräzision“ (HTML `:33`; `exakt in IEEE-754` nicht mehr vorhanden).
   - (4) „keine Mertens-Schätzung“ (HTML `:27`; `keiner Mertens` nicht mehr vorhanden).
   - (5) „alle 18 festen Punkte mit `X ≥ 1`“ (HTML `:98`; `alle 19 festen Punkte` nicht mehr vorhanden).
   - (6) „ganzzahlige Stellen `X ∈ ℕ` (potenzielle Sprungstellen von `ψ`)“ / EN „integer points (potential jumps of `ψ`)“ / JS `fmt(null)` `'— (ganzzahlige Stelle/Rand)'` (`:55`, `:164`, `:198`).
   - (7) DE-Player-Schritt 6 (`:73`) und EN-Abschnitt 7 Punkt 6 (`:163`) nennen beide exakt alle 4 In-Modul-Konsumenten (`A_ramp_eq_integral_psi`, `R_cheb`, `hasDerivAt_A_ramp_of_not_nat`, `hasDerivAt_R_cheb_of_not_nat`) und 0 externe Lean-Konsumenten.
   - (8) `<div class="table-wrap">` um Abschnitt-5-Tabelle (`:108`, `:115`; insgesamt 4 `table-wrap`, visuell in `desktop.png` und `mobile.png` bestätigt, `no horizontal overflow mobile [390, 390]`).
   - (9) Auflösungsvermerk in `process-incidents.md` §3 (`:31`) sowie Dokumentation des Turn-1-Zyklus in §4 (`:33-38`).
5. **Unveränderte Integrität:** `typeDeps` (1) und `proofDeps` (35) deckungsgleich mit Pin `4baa18cd…`; kein `FORMAL VERIFIZIERT`; Badge `KEIN RH-BEWEIS` & `COORDINATOR-REPRODUKTION`; Atlas-QA `chebyshev-ramp-a-ramp-atlas-local-03` 10/10 OK (SHA `036ca354…`). Keine neuen P0/P1/P2-Befunde.

---

## 3. Nicht-blockierende operative Hinweise (für Curation-/Post-Review-QA)

1. **`scripts/qa_chebyshev_ramp_a_ramp_page.py:221`:** Prüft nach Umstellung auf `derivationVerified: true` derzeit `"Verdict: LOCAL_L0_PASS" in review_text` (also nur in `chebyshev-ramp-a-ramp.md`, das Turn 1 `LOCAL_L0_FAIL` ehrlich preserviert!). Beim Finalisieren ggf. auf `bound_text` / `LOCAL_L0_PASS_DELTA_CONFIRMED` erweitern, damit der Turn-1-Record unverändert erhalten bleiben kann.
2. **`process-incidents.md:38`:** Nennt `chebyshev-ramp-a-ramp-atlas-local-02/` (der finale Atlas-QA-Lauf nach dem Rebuild ist `atlas-local-03/`, ebenfalls 10/10 OK). Kein Blocker.

---

## 4. Explizite Grenzen

- Nur **`LOCAL_L0`** geprüft (lokale Lean-4.35.0-rc4-Kompilierung, Export, Kontrollen, lokale Browser- und Atlas-QA); **kein neuer Nanoda-Replay** ausgeführt.
- **Keine externe Drittprüfung** (interner unabhängiger Read-only-Review).
- **Kein PNT-Beweis, keine Mertens-Schätzung, keine formalisierte `R_cheb`-Asymptotik, kein RH-Beweis, kein M1/T09- oder SSZ-Abschluss.** Numerische Browser- und mpmath-Werte sind Illustrationen, kein Beweis.
