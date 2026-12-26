# Unabhängiger Read-only-Review — INITIAL, INVALID as pinned

Unit: `a_derivative-6a41c19cdd` / `RHPhaseParity.A_derivative`  
Reviewer: `a_derivative_review` (Explore, strikt read-only, Turn 1)  
Input manifest: `data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/review-input/manifest.json`  
Manifest SHA-256: `ee5807fe13055e0be642af96bba5978abb478343923f1b194593b41136be3093`

## Verdict

Verdict: INVALID (as pinned) — one open P1: the hash-pinned public page asserts completed independent-review evidence that does not exist (dead link).

derivationVerified: true — statement, chain-rule proof term, kernel dependencies and numerics independently re-derived and confirmed correct.

This initial verdict is preserved. It is not a verified curation and not an external third-party review.

## Exact identity inspected

- Page `proofs/xi-phase-a-derivative.html`: `fbb10c2e7ea157838bcb4ebbffb903abe6abe07dabae170a10825ee591053815`.
- Kernel pin: `f29befbc03cf9a665471c5ac0e79e139d66362fb83d9a3e0f5fe81c6da1a22d8`.
- Official target reports run1/run2: `3b180aae8d48c74c9a3f4bf4d87f441bcffd0def16b7de485588b14887de9457`.
- Official control reports run1/run2: `e3a863748e08fb845a2e7b067305c706495c97c6c6101c4ea42f0db6dfa19313`.
- Source: `forschung/riemann/xi/XiPhase.lean`, commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`, SHA-256 `504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6`; target block lines 60–64 SHA-256 `439dd4cf19794accae48335be5626cea0b042b99f64082c368a59fd78caf106e`.

The reviewer recomputed 28/30 text-artifact hashes; the two PNGs were visually inspected but not hash-recomputed through the text-only reader.

## Independent mathematical derivation

`A(t)=Re X(it)`, `v(t)=it`, `v'(t)=i`. The complex chain rule gives `d/dt X(v(t))=X'(it)·i`. Continuous real-linear projection gives `A'(t)=Re(X'(it)·i)`. With `w=X'(it)`, `mul_I_re` yields `Re(w·i)=−Im w`. Therefore exactly `HasDerivAt A (-(deriv X (t*I)).im) t` for every real `t`. No zero hypothesis and no RH assumption occurs.

The 103 proofDeps contain no self-reference, `A_second`, `laguerre_boundary`, `laguerre_limit`, `rh_of_P*`, `RiemannHypothesis` or `sorryAx`. Consumers are downstream only. Axioms are exactly `Classical.choice`, `Quot.sound`, `propext`; the probe covers 15/15 constants. The independent numerical re-implementation confirmed the displayed derivative values and the identity `Re(iw)=−Im w`.

## Findings

### F1 — P1, open, blocks verified

The initial page says in German and English that the independent review and hash binding **are recorded** in `data/proof-atlas/review/xi-phase-a-derivative.md`, but that file did not exist at review time. The machine-readable curation was correctly `pending`; the page contradicted it. Required fix: neutral status wording and actual review artifact, followed by a delta review and new hash binding. The QA must check local evidence links.

### F2 — P2, open

The table says “60-stellige mpmath-Referenz”, but its literals were hardcoded in the builder; pinned QA used dps=50, and near-zero values at external zero ordinates are floating-point noise. Required fix: version the actual dps=60 generator and output, make the builder consume them, disclose the independent dps=50 QA and near-zero tolerance, and include both zero ordinates.

### F3 — P2, open

The badge `FORMAL VERIFIZIERT` did not distinguish coordinator kernel reproduction from independent review. Static HTML search also did not show the pending unit in indexes, although runtime ingest/atlas links were separately QA-tested. Required fix: precise coordinator badge and runtime listing verification; no claim that static source search proves runtime absence.

## P01–P08 initial assessment

| ID | Principle | Status | Severity | Evidence | Resolution |
|---|---|---|---|---|---|
| P01 | Zero Fitting | PASS | P2 | L0: fixed QA inputs, no fitting/optimization; sliders illustrative | closed |
| P02 | Anti-Circularity | PASS | P2 | L0: pin forbid-list, downstream consumers, independent chain control | closed |
| P03 | Independent Derivation | PASS | P2 | L0: source-derived chain rule and DE/EN comparison | closed |
| P04 | Fixed-Input Validation | PASS | P2 | L0: frozen hashes/toolchain/packages/acceptance before official runs | closed |
| P05 | Predictive Validation | JUDGMENT | P2 | L0: pure formal proof; no empirical prediction claimed | not-applicable |
| P06 | No Post-hoc Adjustment | PASS | P2 | L0: failed preliminary control and controlRevision 2 preserved | closed |
| P07 | Independent Verification | PARTIAL | P1 | L0: solid coordinator reproduction, but nonexistent review evidence claimed on page | open — F1 |
| P08 | Falsification First | PASS | P2 | L0: exact one-line sign mutation, sorry and contamination controls | closed |

## Reviewer limits

Shell/Lean/Chromium/network execution was policy-denied for the reviewer. No new compile or browser run is attributed to the reviewer. The 20-module cache was not rebuilt; only the three declared fresh modules and artifact hashes were inspected. Git history and binary PNG hashes remain coordinator evidence. No external third-party review, new Nanoda replay, RH proof, sign-gate closure, M1/T09/SSZ result or empirical validation is claimed.

## Required delta review

A new page/builder/QA/reference revision must resolve F1–F3 without changing the target theorem or official fixed inputs. The delta review must inspect the new hashes, the versioned dps=60 references, local-link QA and runtime indexes, then issue a separate final verdict. Until then `derivationVerified` in the curation remains false and `integrityAudit.status` remains pending.
