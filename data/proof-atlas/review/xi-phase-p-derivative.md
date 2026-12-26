# Independent review — P_derivative (turn 1)

```
Verdict: LOCAL_L0_PASS
derivationVerified: true
scope: LOCAL_L0 only; no public or closure claim
unit: p_derivative-031384e8ce · RHPhaseParity.P_derivative
reviewer: p-derivative-independent-review (Explore config, strictly read-only; no edits, no Lean, no browser, no network, no credentials, no other units)
reviewedPageSha256: 81c66049d90a04d85caff48a5e20c1dc74011302b0d013e434a325a44bdf2324 (46571 bytes; superseded by delta review, see xi-phase-p-derivative-delta.md)
reviewedAtSourceCommit: 0bf3722a4e9bb07344f3b615fa00cf148182b36c
```

This file registers the independent reviewer's turn-1 verdict. The original PENDING placeholder is preserved unchanged as `xi-phase-p-derivative-pending.md` (SHA-256 `75bbfd1fe9fa7b2c9a2f1df7a877e606ac18b7959cea06ba2f7f351208d72ecd`); it was never evidence of a verdict.

## Verdict summary (reviewer's words, condensed without changing substance)

LOCAL_L0_PASS. Every mandated check passed. No mathematical error, no hash mismatch, no circularity, no fabricated evidence found.

## Independent mathematical derivation (derived first, then compared)

The reviewer independently derived, from `XiTransverse.lean` (def P) and `XiPhase.lean:74-82`:

- `z(x) = x+it`, `dz/dx = 1`
- `P(x,t) = Re(F·G)` with `F(u)=X'(u+it)`, `G(u)=conj(X(u+it))`
- `F'(u) = X''(z)`, `G'(u) = conj(X'(z))` (via `X_horizontal` + `.star`)
- `(F·G)' = X''(z)·conj(X(z)) + X'(z)·conj(X'(z)) = X''(z)·conj(X(z)) + |X'(z)|²`
- `∂ₓP = Re(X''(z)·conj(X(z))) + ‖X'(z)‖²`

This matches the Lean statement and the proof term line-by-line (`hl` → `hd` via `X_entire.deriv` + chain rule → `hd.mul (X_horizontal x t).star` → `reCLM` projection → `simpa` with `Complex.mul_conj`/`normSq_eq_norm_sq`). The German and English derivations on the page both match and quote the actual Lean lines verbatim. The sign-mutated BrokenTarget (only diff: `+`→`-` before the norm term, line 76) is rejected by strict compilation.

## Dependency direction (all confirmed by the reviewer)

- Pin axioms exactly `["Classical.choice","Quot.sound","propext"]`, no `sorryAx` (pin + axiom-probe.log: all 15 module constants clean, target first).
- proofDeps (177) contain `X_entire`, `X_horizontal`, `P`, `X`, `Differentiable.deriv`; absent: self `P_derivative`, `A_derivative`, `A_second`, `laguerre_boundary`, `laguerre_limit`, all RH targets, `sorryAx`.
- Consumers verified from source: `laguerre_boundary` calls `P_derivative` directly (XiPhase.lean:89); `laguerre_limit` only indirectly via `laguerre_boundary`. No circularity.

## Hash recomputation (reviewer, zero mismatches)

Target block `fb1d5a871c39b0176c5f79d8864dfe16f8be1f0e36f62c3b1324a3d7c3c4b841`; page (turn-1 revision) `81c66049d90a04d85caff48a5e20c1dc74011302b0d013e434a325a44bdf2324`; kernel pin `cd5c7e48be5e9ae7bbcb9c5f88f2681a4eb9dd5831e90c2182dceabd17a257df`; official target report `47d1a555a2165911cfcba1402a989ef53efe86605f4fe130980805a62728543b`; official control report `9a22262d6f6422b5e4c52348d7e831af855930fd649bc87fb824e315f2ed865e`; source record `85468105223f203916a844a76ba8f41ce0f8af9ddc86b5525d4b85e8e35f53c5`; history `058b750a6617742e45b4ab072e552f72e5cbb2fe063e3cbf517ed79df94a407a`; evidence summary `3433110decb924b98bbb0d73a1c7e3cb2f19b94ebc5ead51013cc040f72303d5`; numerical references `12f45879a3f351bdfab780d431543077d1f7c118e64f7f05f2fec339796c27ea`; preliminary/repeat QA (turn-1 page) `1bcbe25bd72fb88c2ee1c2f7a526932e3d0cc3547133e13febbd5f0b9291c565`; pending curation `e2daed7290d58449a5fac0e7615ff274a012559ef7597e6f23df71bd0eb77d49`. Both target runs byte-identical (7/7 artifacts), both control runs byte-identical (10/10). All matched.

## Turn-1 findings

- P1: pending curation referenced goldset CSV `data/proof-atlas/review/xi-phase-p-derivative-principles.csv`, which did not exist yet. → Resolved by coordinator: CSV created with P01–P08 (see delta/turn-3 records).
- P2: empty directory `qa/xi-phase-p-derivative-local-preliminary-failed-js/`; incidents §8 wording misleading. → Resolved in delta (change 2).
- P2: lab "direct" product-rule value uses finite-difference X′/X″ with the same h; disclosure only implicit. → Resolved in delta (change 1).

No P0 findings.

## Checks the reviewer could not fully perform (honest limitations)

Git history claims (shell denied; mitigated via ref + working-tree hashes), independent mpmath recomputation of absolute ξ values (no exec; mitigated via internal-consistency recomputation to ~1e-16 plus generator hash match), Lean compilation (prohibited; rested on preserved hash-verified logs), exhaustive consumer grep beyond 40 swept files (kernel proofDeps check is the authoritative anti-circularity evidence and passed completely).
