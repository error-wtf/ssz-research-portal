# Unabhängiger Read-only-Review — INITIAL INVALID + DELTA VALID

Unit: `a_derivative-6a41c19cdd` / `RHPhaseParity.A_derivative`  
Reviewer: `a_derivative_review` (Explore, strikt read-only, Turns 1–2)  
Dieses Dokument ist eine coordinator-authored, inhaltlich geprüfte Kondensation der beiden unabhängigen Berichte; es ist keine externe Drittprüfung und nicht die wörtliche Reviewer-Ausgabe.

## Verdicts and revision chain

Initial verdict (Turn 1, preserved): **Verdict: INVALID** as pinned — page claimed nonexistent review evidence; mathematics was nevertheless independently confirmed.

Final delta verdict (Turn 2, corrective revision): **Verdict: VALID**.

derivationVerified: true — statement, chain-rule proof term, kernel dependencies and numerics independently re-derived in Turn 1 and re-confirmed in Turn 2.

The initial report and goldset remain separately versioned as `xi-phase-a-derivative-initial.md` and `xi-phase-a-derivative-principles-initial.csv`. The initial INVALID is not retroactively converted or hidden.

## Exact final delta identity

- Page `proofs/xi-phase-a-derivative.html`: **`258dd0d04ec489ff6f0cd921582391440f12c3aa7e238f0d120eca6c30976c3d`**; supersedes `fbb10c2e7ea157838bcb4ebbffb903abe6abe07dabae170a10825ee591053815`.
- Delta manifest `data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/delta-review-input/manifest.json`: **`2f6d0576fa53f6f601226d55da5584dd4beb8c65e27b686d1f87da7d2b36eaec`**, 31 pinned items; 30/31 independently recomputed by the reviewer, with the large single-line `queue-items.json` explicitly limited by reader range. Coordinator chunk hashes belong in the final binding.
- Initial manifest: `ee5807fe13055e0be642af96bba5978abb478343923f1b194593b41136be3093`.
- Kernel pin: **`f29befbc03cf9a665471c5ac0e79e139d66362fb83d9a3e0f5fe81c6da1a22d8`**.
- Official target reports run1/run2: **`3b180aae8d48c74c9a3f4bf4d87f441bcffd0def16b7de485588b14887de9457`**.
- Official control reports run1/run2: **`e3a863748e08fb845a2e7b067305c706495c97c6c6101c4ea42f0db6dfa19313`**.
- Numerical references: **`98ba8f633f29c30a4d4675013f084d6a5dede0863f5772f2158882c17f2ec41a`**.
- Delta QA and repeat: **`4c7a5527a93f4a1737aaf4d067090136f1a43074ba8005432ad02c1ece807eeb`**, byte-identical, 72/72.
- Source: commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`, `XiPhase.lean` SHA-256 `504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6`; target block lines 60–64 SHA-256 `439dd4cf19794accae48335be5626cea0b042b99f64082c368a59fd78caf106e`.
- Initial review artifact: `0c960a30b599ea537c21a49f85d32584765c46aa359c681c067d5eebff8b525d`; initial goldset: `c962738f3c3bf6d2fc9559528a0b64b07e8b6e8f760278b106fc5a101687d04f`.

The Lean target, kernel pin, official reports and official fixed inputs are byte-identical to Turn 1. Only the editorial/provenance revision and coordinator process artifacts changed.

## Independent mathematics (unchanged and re-confirmed)

`A(t)=Re X(it)`, `v(t)=it`, `v'(t)=i`. Complex composition gives `d/dt X(v(t))=X'(it)·i`; continuous real-linear projection gives `A'(t)=Re(X'(it)·i)`. With `w=X'(it)`, `mul_I_re` yields `Re(w·i)=−Im w`, exactly `HasDerivAt A (-(deriv X (t*I)).im) t` for every real `t`.

The 103 proofDeps contain no self-reference, `A_second`, `laguerre_boundary`, `laguerre_limit`, `rh_of_P*`, `RiemannHypothesis` or `sorryAx`. Consumers are downstream only. Axioms are exactly `Classical.choice`, `Quot.sound`, `propext`; 15/15 constants are probed. No RH, sign-gate, M1/T09 or SSZ conclusion follows.

## F1–F3 resolution

- **F1 CLOSED.** German and English review wording is neutral; the link alone implies no verdict. The actual initial review artifact exists and preserves INVALID. Local-link QA checks every local evidence/asset path; 26 page links and 49 focused-shell links were checked. Pending curation does not claim verified status.
- **F2 CLOSED.** A deterministic, versioned mpmath dps=60 generator produces `numerical-references.json`; the builder verifies dps, five rows and generator hash before inserting values. All five rows match the JSON. Caption and boundaries disclose coordinator dps=60, independent dps=50 QA, absolute tolerance and near-zero floating-point noise. Both external zero ordinates are included; they are not zero verifications.
- **F3 CLOSED.** Badge is `KERNEL-EXPORT · COORDINATOR-REPRODUKTION · KEIN RH-BEWEIS`; QA requires it and rejects the old broad wording. Runtime Proofs/Atlas listing and exact deep link pass 10/10. Static HTML shells render client-side from the pinned curation index, so static string absence is not evidence of runtime absence.

## Process incidents

`process-incidents.md` discloses the initial INVALID, the delta QA variable-shadowing failure and the builder-override restoration bug with transient local 44-count. The a4 page was restored to HEAD `0ac9d53642526ad82d0f55346aae26c967e5b13160a43dae9fe98b3b924024be`; final builder evidence has 16 byte-identical builders plus one explicit override with `restoredAfterOverride=true`. Before the portal-wide theme delta the legacy count was 45. After verified ingest, fail-closed public-hash checking correctly reports **32 complete + 13 legacy theme-public-pending + 1 new-unit public-pending**, with `staleCount=0`; old public content hashes are not reused for the new theme bytes. The transient 44-count was not committed or deployed according to coordinator evidence; no pinned artifact contradicts this. Missing failed-run artifacts are explicitly disclosed rather than reconstructed.

## Final P01–P08 assessment

| ID | Principle | Status | Severity | Evidence | Resolution |
|---|---|---|---|---|---|
| P01 | Zero Fitting | PASS | P2 | L0: deterministic generator, fixed inputs, no fitting; sliders illustrative | closed |
| P02 | Anti-Circularity | PASS | P2 | L0: unchanged pin/forbid-list and downstream consumers | closed |
| P03 | Independent Derivation | PASS | P2 | L0: source-derived chain rule, DE/EN and numerical identity | closed |
| P04 | Fixed-Input Validation | PASS | P2 | L0: official inputs unchanged; delta frozen separately | closed |
| P05 | Predictive Validation | JUDGMENT | P2 | L0: pure formal proof; no empirical prediction; near-zero noise disclosed | not-applicable |
| P06 | No Post-hoc Adjustment | PASS | P2 | L0: initial INVALID and process failures preserved; new references independently regenerated | closed |
| P07 | Independent Verification | PASS | P2 | L0: **LOCAL_L0 only** for this revision chain; F1 removed, two byte-identical 72/72 reports; external third-party reproduction NOT_RUN | closed for local revision |
| P08 | Falsification First | PASS | P2 | L0: unchanged sign/sorry/contamination controls; failures documented | closed |

No P0, P1 or P2 finding remains open.

## Non-blocking P3 observations and disposition

1. The reviewer could not recompute the full 10.4 MB single-line `queue-items.json` through the bounded reader. Coordinator evidence: full-file and chunked SHA-256 are recorded in the final binding; the pinned `work-queue.json` counts were independently cross-checked.
2. Delta1 error log and transient builder report were not retained; this gap is explicit in `process-incidents.md`. No replacement evidence is fabricated. Future failed runs should be retained.
3. Independent dps=50 browser QA covers `t ∈ {0, ±5, γ₁}`, while γ₂ is in coordinator dps=60 references and was independently recomputed by the reviewer in Turn 1. This remains a non-blocking coverage observation, not a hidden failure.
4. The pending curation had `integrityAudit.openFindings: []` despite the initial open F1. The initial CSV preserves the open P1; final `openFindings: []` is used only after this VALID delta and final hash binding.
5. Static `proofs.html` and `proof-atlas.html` were not in the delta manifest. Runtime mechanism and pinned curation index were inspected; final public byte verification additionally includes both central shells.

These P3 observations do not block the local revision verdict and are not represented as external review or public verification.

## Reviewer limits and evidence boundaries

Shell/Lean/browser/network execution was policy-denied for the reviewer. No new compile, browser run, git-history verification or public fetch is attributed to the reviewer. The 20-module cache was not rebuilt. Runtime listing QA and the never-deployed statement for the transient count are coordinator evidence. The review artifact is a faithful coordinator condensation, not verbatim reviewer output. No external third-party review, new Nanoda replay, whole-repository build, RH/sign-gate/M1/T09/SSZ closure or empirical prediction is claimed.

The coordinator may now bind this VALID delta to the exact page and metadata, flip the curation from pending to verified, and run the separate final local/public QA. Those subsequent runs are coordinator evidence and do not enlarge the reviewer's scope.

## Technical theme-delta addendum

A separate read-only technical review, `theme-delta-review`, returned **Verdict: VALID**. Its coordinator condensation and disposition are versioned as `data/proof-atlas/review/xi-phase-a-derivative-theme-delta.md`. The exact theme manifest is Revision 3, SHA-256 **`ab14fc3f4b95fa58b2b8acd9ceb431032fd97726071c1ae700b6a7e0589caada`**; the portal-wide report is **`8d8e48a38b7cc58582352fc666dda758dd5cbe85d36895489fa93e567c7b3319`** with 72/72 pages and 970/970 checks, zero failed checks and zero contrast failures.

The A_derivative HTML remains **`258dd0d04ec489ff6f0cd921582391440f12c3aa7e238f0d120eca6c30976c3d`**, so this addendum does not alter the mathematical DELTA VALID revision. Independent full-file hash reconstruction confirmed that all eleven modified legacy proof pages differ only by the declared presentation nodes. Coordinator regression evidence is 72/72 declaration QA, Shell 42/42 with 1,175 checks and 444 links, Library 210/210 with all 6,909 rows, Atlas 10/10, 17 builders (16 byte-identical plus one documented override), and 124 unittests with nine skipped.

The theme report separately retains 90 pre-existing CSP console diagnostics and two `atlas.html` page errors; they are not claimed fixed. The library now has eight rather than nine samplePageErrors because the earlier `metric.html` title error is absent after the formula-fallback correction. Public rebinding of the thirteen legacy curation records on the eleven changed pages remains **PUBLIC_PENDING** until actual public bytes and post/repeat reports are registered; old content hashes are not represented as evidence for the new theme bytes.
