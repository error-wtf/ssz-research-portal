# Delta-review input after initial INVALID

This directory freezes the corrective revision for independent delta review.
It does not presume a VALID verdict. The initial INVALID report and goldset are
preserved separately. The Lean target, kernel pin and official reproduction
reports are unchanged.

Corrections under review:

1. Neutral review wording and a coordinator-specific badge; actual initial
   review artifact exists and local-link QA is enforced.
2. Versioned deterministic dps=60 mpmath generator/output consumed by the
   builder; independent dps=50 browser QA and near-zero limits disclosed.
3. Runtime Proofs/Atlas listing and exact deep links retested.
4. Extended QA: 72/72 checks, two byte-identical reports, all local evidence
   paths existing, reference hashes and pending/verified consistency checked.
5. `process-incidents.md` discloses the initial INVALID, a QA variable-shadowing
   failure and a builder-override restoration bug with transient local 44-count.
   The a4 page was restored to HEAD and the legacy 45-count was verified again;
   nothing was committed or deployed during these incidents.

The reviewer should issue a new independent verdict for the exact hashes in
`manifest.json`, especially F1–F3 and P07. No public reachability, external
third-party review, new Nanoda replay, RH/sign-gate/M1/T09/SSZ closure or
empirical prediction is claimed.
