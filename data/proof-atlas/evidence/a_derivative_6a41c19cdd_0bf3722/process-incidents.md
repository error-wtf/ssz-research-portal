# Process incidents in the A_derivative curation revision

These incidents are coordinator/QA process findings, not changes to the Lean theorem or its official fixed inputs. No commit, push or public deployment occurred during any incident.

## 1. Initial independent review: INVALID as pinned

The independent read-only reviewer confirmed the mathematics (`derivationVerified: true`) but returned `Verdict: INVALID` because the initial page claimed an already recorded independent review while the linked document did not exist. F2 concerned unversioned table provenance and F3 the broad badge/listing wording. The initial report and P01–P08 goldset are preserved as:

- `data/proof-atlas/review/xi-phase-a-derivative-initial.md`, SHA-256 `0c960a30b599ea537c21a49f85d32584765c46aa359c681c067d5eebff8b525d`.
- `data/proof-atlas/review/xi-phase-a-derivative-principles-initial.csv`, SHA-256 `c962738f3c3bf6d2fc9559528a0b64b07e8b6e8f760278b106fc5a101687d04f`.

The corrective page/reference/QA revision is subject to a separate delta review; the initial INVALID is not hidden or converted retroactively.

## 2. Delta QA variable-shadowing failure

The first extended QA run (`data/proof-atlas/qa/xi-phase-a-derivative-local-delta1/`) stopped with `TypeError`: a local-link loop variable `target` shadowed the Lean target-block string. No mathematical check failed and no report was produced. The loop variable was renamed to `target_path`. The next two independent output directories passed 72/72 checks and produced byte-identical reports, SHA-256 `4c7a5527a93f4a1737aaf4d067090136f1a43074ba8005432ad02c1ece807eeb`.

## 3. Builder-override restoration bug and transient 44-count

While adding the fifth explicit builder, the guard encountered a pre-existing a4 breadcrumb override: the published a4 page has `Research`, while current metadata generation produces `Historische Fassungen`. The first override-aware guard compared the normalized output correctly but failed to restore the generated file after a successful override. Consequently the local a4 page temporarily differed from HEAD and the next ingest correctly dropped `publicly_reachable` for a4, yielding a transient total of 44 completed items instead of 45. The transient builder report observed SHA-256 `a8a8fa28b85d51047dc584b83329518c3530ec7ab0402d83d1e47810044a7a5f`; it was overwritten by the corrected final run and is not represented as retained evidence.

Immediate recovery:

1. Restored `proofs/e067b2a3radial-a4.html` from the saved pre-run bytes and verified equality with `git show HEAD:proofs/e067b2a3radial-a4.html`.
2. Restored SHA-256 is exactly `0ac9d53642526ad82d0f55346aae26c967e5b13160a43dae9fe98b3b924024be`; `git diff --exit-code` for that page was empty.
3. Changed `scripts/qa_portal_builders.py` so every successful curated override restores the original working-tree bytes and records `restoredAfterOverride=true`. `generatedSha256` and compared `afterSha256` are separate; `byteIdentical=false` remains explicit.
4. Re-ran all 17 builders: 16 byte-identical and one explicitly documented override, with the a4 page still at `0ac9d536…` afterward. Final builder report SHA-256 `413bbb648e0cbcc4848412bc81c7b7a3e97ed11da012a7a1b194a85ed6674365`.
5. Re-ran ingest: 6,909 declarations, 46 curation records, 45 completed/publicly reachable legacy items, `staleCount=0`; `a4-d8afd8733f` is complete with no next actions, while only `a_derivative-6a41c19cdd` remains pending review/integrity/publication.

The transient 44-count was never committed, pushed or deployed. The public a4 deployment was not changed by this local incident. This note is included in the delta-review input so the process failure and its repair remain visible.

## 4. Portal-wide theme delta and fail-closed public hashes

The first coherent 72-page theme audit (`theme-portal-full-01`) found 29 failed checks: two pages whose theme initialization was interrupted by an undefined formula-rule title, one mobile overflow, several dark plot/link contrasts and related issues. The second run (`theme-portal-full-02`) had zero failed functional checks but one light-navigation contrast failure. Fixes included a formula-rule fallback, theme-aware plot backgrounds and colors, mobile grid/long-code constraints, and darker light-muted/gold tokens. The final report `theme-portal-full-03` passes 72/72 pages and 970/970 checks with zero failed checks, contrasts or response errors.

The final report still lists 90 pre-existing CSP inline-style console diagnostics and two `atlas.html` page errors (`reading 'length'`). They remain separate maintenance findings and are not claimed fixed. The earlier `metric.html` title error is absent after the fallback correction; the library therefore has eight rather than nine samplePageErrors. A focused metric report and before/after library reports preserve that change.

The first shell run after the CSS changes was 41/42 because the test expected dark plot tokens on a light page. The assertion was made theme-dependent with exact light/dark token equality, not relaxed; the rerun passes 42/42 with 1,175 checks and 444 links. The historical shell preservation test initially rejected nine intentional theme edits. Instead of weakening it, the coordinator added a revisioned manifest, 11 before-copies and full-file reversibility tests for every changed page, including the two added pages. The complete suite passes 124 tests with nine skipped.

An independent read-only technical reviewer returned **VALID** and independently reproduced all 11 before-hashes after removing only the declared presentation nodes. Its F1/F2/F4/F5/F6 hygiene findings were closed by manifest Revision 3 and the stronger full-file test. Residual CSP/atlas diagnostics remain explicit.

Verified ingest then correctly dropped `publicly_reachable` for the 13 legacy curation records on the 11 changed pages because their old public content hashes do not match the new local bytes. The resulting state is **32 fully complete + 13 legacy theme-public-pending + 1 new-unit public-pending**, with 46 records and `staleCount=0`. This is intentional fail-closed behavior, not a regression to be hidden by reusing old hashes. C1/C2 registration must fetch actual public bytes, preserve previous evidence in `publicEvidenceHistory`, and restore completion only after public post/repeat evidence is green. No commit, push or public deployment occurred for the local incidents documented in sections 1–4.

## 5. Public favicon 404 after C1 and exact head-move repair

C1 `b37207a3d8d3955614c66daebb5c6f8441dcb72f` deployed successfully and the public A_derivative QA passed 72/72. The first public theme report was functionally green but had 91 console messages instead of 90: an additional `mathematics.html` 404 for `https://error-wtf.github.io/favicon.ico`. Registration stopped fail-closed. The cause was a favicon link after `</head>`; the local server masked the issue because its root favicon exists, while the public origin root does not.

The existing icon link was moved into the head on seven pages: `mathematics.html`, `observations.html`, `qubits.html` (previously after `</html>`), `recursive-closure.html`, `schrodinger.html`, `weak-field.html` and `workbench.html`. Only mathematics had the observed public 404; the other six are preventive fixes of the same structural class. All 72 pages now have exactly one correct relative icon link in the head.

The local post-fix report `theme-portal-full-04` passes 72/72 pages and 970/970 checks with 90 CSP and two atlas diagnostics. The independent follow-up reviewer returned VALID with public-pending reservations. Seven C1 before-copies and a new unit test prove exact move-only reconstruction; the suite passes 125 tests with nine skipped. Manifest SHA-256 is `68ff49d68c09987a675db1290c93039525dce51c39187d500b43aa540183c79f`; review and test evidence are versioned separately. The reviewer’s stale-pin concern was recomputed and disproved for current bytes: theme manifest and `full-03` both equal `8d8e48a38b7cc58582352fc666dda758dd5cbe85d36895489fa93e567c7b3319`.

The public 404 report is preserved as `favicon-delta/public-c1-pre-404-report.json`. **Public fix remains PUBLIC_PENDING until C1b is committed, deployed and publicly re-crawled.** No public registration has been executed.
