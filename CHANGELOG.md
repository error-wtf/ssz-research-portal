# Changelog

## 2026-12-21 — Individual Theta A definition and private kernel evidence

- Added `proofs/theta-a.html` for private `ThetaSeriesDifferentiation.A`: exact source and LaTeX statement, five authored derivation steps, interactive Gaussian partial sums with a derived tail bound, weighted identity, derivative plots, examples, edge cases and explicit non-RH scope.
- Produced a fresh six-module replay with pinned dependencies, warning-as-error and a negative axiom control, plus a `trustLevel=0` kernel export for `_private.ThetaSeriesDifferentiation.0.ThetaSeriesDifferentiation.A`. A current hash-bound curation override now admits exactly this private record without globally matching or normalizing internal names; regression tests cover stale hashes, wrong names, namesakes and internal isolation. The real queue diff changes only `a-4ca9f74256`.
- Two independent mathematical read-only reviews passed with no logic or security findings. Local evidence in `data/proof-atlas/qa/theta-a-local/` records 41/41 declaration checks, 69/69 Python tests, 27/27 general browser checks and 16/16 Mellin checks. Public HTTP evidence remains a separate deployment gate.
- Made curated-player browser regressions data-driven: current player options and independently verified review badges are counted separately from live curation data instead of using a hardcoded total.

## 2026-12-21 — Public evidence registration, worker-state correction and mobile wrapping

- Registered HTTP-200, byte-identical SHA-256 evidence for all six individual proof pages at public portal commit `b496100`; the versioned public general run passed 26/26 checks without console, page or response errors, and the Mellin run passed 16/16 checks without console or page errors (its script does not maintain a separate response-error list). Fourteen public screenshot files (twelve enumerated in the general report plus two separate Mellin captures) were retained and visually reviewed.
- Regenerated the evidence queue with `publicly_reachable=6` and `fullyComplete14of14=6`; the worker has no active claim and no stale blocked entry. The 6,770 source-derived steppers and 6,771 visualization suggestions remain explicitly excluded from curated completeness.
- Fixed worker refresh logic so completed queue items cannot remain blocked while no claim is active, and added a regression test for this coordinator-driven evidence registration path.
- Fixed long source paths overflowing the mobile home-detail panel. The new element-level browser check measures the path against its panel instead of checking only document width. Pre-deployment checks for this change set passed 63/63 Python tests, 27/27 general browser checks, 16/16 Mellin checks, JavaScript utility/syntax checks and provenance validation; all six registered proof content hashes remained unchanged.

## 2026-12-21 — Public Proof Atlas, evidence queue and six individual proof pages

- Integrated a prominent searchable Proof Atlas into the public home page without removing the existing SSZ research content: seven domains, declaration search, verification metrics, source/dependency links, curated previews and open obligations.
- Added strict per-declaration evidence rules and persistent, locked/atomic worker claims. Module documentation, generic source steppers, keyword visualization suggestions and intended deployments no longer satisfy curated or public completeness fields; stale or malformed source hashes reset curation evidence. Full SHA-256 bindings, declaration-specific kernel receipts and ISO timestamps are fail-closed.
- Hardened the auto-published Atlas against upstream stored XSS and unsafe URL/path injection, replaced hardcoded 'curated' players with versioned curation records, and made all displayed counts commit-driven. Independent route-poisoning probes produced zero script executions or injected elements.
- Completed two independent review-fix cycles: unknown fragments now retain the default explorer, all ingest outputs are atomic and serialized with claims, live-domain hashes govern curated players, and `revision_current` honestly reports six current curation records rather than 6,771. The final coordinator run passed 62/62 tests including nine browser regressions.
- Added six individually reviewed proof pages with mathematical derivations, original Lean source, interactive visualizations and proof players, including the elementary Mellin nonvanishing theorem with an exact imaginary-axis counterexample family. The RH page documents only the conditional producer implication, not an unconditional proof of RH.
- Added fresh RH_A11 and V27 compile/axiom evidence, independent review records, deployment metadata and responsive desktop/mobile styling. Absolute local paths were removed from newly published evidence.
- Added the versioned Playwright browser QA runners. Local pre-deployment results: 26/26 general checks and 16/16 Mellin-specific checks, no console/page errors and no horizontal overflow at 390 px. Explicit relative favicon links prevent organization-root 404s on direct page visits. Public HTTP evidence and public screenshots remain a separate deployment gate.
- Honest coverage at `beweise@91657a9`: 6,771 indexed declarations, 5,437 theorems/lemmas, six curated pages and zero 14/14 records before public HTTP verification. RH producer, Poisson–Fourier, M1/T09 and open SSZ obligations remain unresolved.

## 2026-10-06 — Catalogue refresh, atlas extension and privacy-filter fix

- Refreshed the public repository catalogue from the live GitHub snapshot: 54 public repositories, 40 classified physics/mathematics; added `SSZ_FULL_CLOSURE`, `SSZ-Transport-Bridge`, `SSZ-Spectroscopy-Bridge` and `Sagnac-Reference-Transport` to the physics classification.
- Extended the local research atlas to 44 mapped repositories with per-repository file/language/test statistics for the four new spectroscopy-layer repositories.
- Re-ran the local corpus inventory (`SSZ_SOURCE_HOME=<private-source-root>`): 13,900 inventoried files, 12,036 text sources, 6,096 test-related records, 39 mapped local repositories including the spectroscopy bridge.
- Fixed a privacy-filter defect in `scripts/inventory_files.py`: a ternary bound over the whole marker assignment silently emptied `PRIVATE_MARKERS` whenever `.private-sources` was absent, so JIF/book-marker paths leaked into `files.json`. The defaults now always apply; extra markers are appended only when the file exists. Measured: 137 paths excluded, 0 marker leaks.
- Extended the inventory roots with `~/SSZ-Spectroscopy-Bridge` (repo lives outside `~/physics` since 2026-10).
- Replaced the frozen `atlas count == 38` validator assertion with a set-coverage check against the public physics catalogue (archived repos still represented).


## 2026-08-05 — Closure synchronization and count semantics

- Synchronized the Recursive Closure canvas with the two directed partial sums, fixed the explicit `r`/`d` series-key bug, and kept the odd sector at zero before its first shared step.
- Added normalized-unit labels, Poincare–Cartan form and contour notation, exact directed/odd tails, loop-integral context, detector proper-time separation and notation-safe `ℓₙ`/`𝒜` symbols.
- Added a shared repository/test-count legend: 48 public GitHub repositories, 36 classified physics/mathematics projects, 38 local atlas entries and 28 test-bearing repositories; 9,300 remains a catalogue-record count.
- Completed the Content Map for all current research, evidence, application and laboratory tabs.

## 2026-08-05 — Public JIF research tab and catalogue refresh

- Added a dedicated JIF navigation tab with the public paper/timestamp/rights notice, canonical counted-phase definitions, two accessible interactive Canvas laboratories, an animated anti-circular workflow and a four-repository constellation.
- Added `ssz-jif-core`, `ssz-jif-forward-lab`, `ssz-jif-bounded-physical-fusion` and `ssz-hilfsdateien` to the public catalogue and local research atlas.
- Corrected repository totals from 43/31/34 to 47 public, 35 physics/mathematics and 38 mapped local public-scope repositories.
- Replaced ambiguous slash fractions on the Overview with typeset fractions and hardened every formula container against internal line breaks while preserving horizontal scrolling on narrow screens.
- Updated validation, navigation, sitemap, content map and publication safeguards for the now-authorised public JIF material.

## 2026-08-03 — Test-evidence dashboard reconstruction

- Added a three-stage runner chronology that preserves the conflicting April snapshot, the intermediate audit failures and the later all-green capture as separate counting units.
- Published the retained `ssz-paper-plots` failures and Starmaps timeout instead of hiding them behind the latest aggregate.
- Added five source-linked numerical diagnostics with observed values, tolerances, interpretations and explicit evidence boundaries.
- Added a claim-to-evidence matrix spanning tested, dataset-conditional, corrected and open statements.
- Added an evidence ladder and a minimum acceptance protocol for future headline results.
- Extended generated evaluation data and validation guardrails for the new audit structures.
- Fixed the browser-breaking non-standard `NaN` values inherited from empty mass bins; generated evaluation data is now strict JSON with `null` for non-finite source values.

## 2026-08-03 — Galactic-orbit evidence pass

- Rebuilt the Galactic Year visual as a provenance-aware comparison of the kinematic, proper-motion, enclosed-mass and Sgr A* point-mass calculations.
- Added propagated input uncertainty, a logarithmic period comparison and an explicit weak-field SSZ clock increment.
- Reclassified the repository's 1.492 km/s output as a point-mass countercheck rather than a competing Solar-orbit prediction.
- Added executable validation bounds for the source-period, angular-period, enclosed-mass and weak-field clock calculations.

## 2026-08-03 — scientific interface and evidence audit

- expanded the reviewed formula catalogue from 58 to 98 equations and rebuilt formula cards with accessible MathJax display, including the pure metric’s inverse, determinant, volume density, coframe and flow form;
- added a dedicated regime-boundary page with canonical strong, C² bridge and weak branches plus an interactive continuity microscope;
- expanded theory, strong-field, local-frame, geodesic, effective-source, rotation, electromagnetic and programme-scope documentation;
- rebuilt the test presentation around a dated 1,296-outcome snapshot, a separately preserved conflicting historical snapshot, Unified execution categories and the 67-pair mass-projection evaluation;
- added cautious summaries and direct repository manuscript links for all 25 numbered papers; removed null-link generation;
- made atlas source paths and repository titles direct links where public remotes exist;
- centralised interactive metric calculations on `assets/js/physics.js`, fixed repeated canvas reallocations and made all animation loops honour pause/reduced-motion state;
- expanded reproducibility rules for environments, data layers, test semantics, anti-circular validation, tolerances and releases;
- corrected glossary entries to distinguish definitions, static-observer relations, captured runs and P0-superseded claims.
- rebuilt the metric-component module against `SSZ-METRIC_COMPLETE`, adding diagonal/flow forms, inverse components, determinant, signature, polar-angle context, radial null slopes and explicit P0 boundaries;
- centralised photon, critical-impact and circular-timelike diagnostics in the published metric engine and added an executable JavaScript consistency test;
- added bootstrap-interval and mass-bin-support visualisations to the Unified Results evaluation;
- clarified the overloaded PPN versus flow meanings of γ and β throughout theory and glossary.
- expanded the evidence portal with a corrected 9,300-row artefact catalogue, category/quantity charts and repository coverage table;
- added source-audited Galactic Year, chord-partition and Schumann-resonance interactive modules with explicit consistency findings and non-claim boundaries;
- reduced Visual Lab CPU load by separating static from animated canvases and throttling animation loops to approximately 30 frames per second.

## 2026-08-03 — Deep research extension

- rebuilt the Starmaps module around 3,000 real Gaia-derived catalogue records,
  four projections, proper-motion vectors, filters, inspection and PNG export;
- added five interactive metric modules for C² continuity, metric components,
  static clocks, spectral shift and radial null travel;
- expanded the theory reference with notation, the six quintic Hermite basis
  functions, operational measurements, statistical inference and a P0
  correction matrix;
- expanded the reviewed formula catalogue from 28 to 58 equations;
- excluded 63 private source files and every private book artefact before public
  inventory, formula and test catalogue generation;
- added a 25-item public SSZ paper catalogue with claim status, topic,
  peer-review guardrails and partial item-level ResearchGate/viXra verification;
- added the searchable `papers.html` research-record page;
- replaced the synthetic 180-point “SSZ starmap” with 240 real observation
  metadata records plotted in their supplied ICRS coordinates;
- removed the illustrative radial sky deformation because it was not an
  observational result;
- expanded the reviewed formula dataset initially to 28 equations with MathJax rendering,
  units, domains, source-text copying and interpretation guardrails;
- expanded theory with connection, curvature, effective-source diagnostics, a
  regularity ladder and paper-to-theory mapping;
- added hard validation for the private-research exclusion and new catalogues.

## 2026-08-03

- preserved the original dashboard in `source-template/`;
- expanded it into eight static English pages;
- corrected the strong/weak blend to quintic C² Hermite matching;
- added Ξ/D plots, reference comparison and calculators;
- incorporated the P0 central non-regularity correction;
- generated 18,308-file, 35-public-scope-repository, 10,084-test and 4,000-formula-candidate catalogues;
- added provenance, conflicts, open questions and validation tooling.
- replaced the broken Chart.js Ξ/D explorer with a dependency-free Canvas renderer,
  including linear/log axes, regime markers, pointer inspection and responsive sizing;
- expanded the theory page with readable HTML fractions, explicit symbol definitions,
  the six Hermite endpoint conditions, geodesic basics, global/interior structure,
  missing fundamental dynamics and falsification criteria;
- recorded implementation drift between the P0 derivative-matched bridge and the
  zero-slope smoothstep currently found in `segmented-calculation-suite`;
- added an eight-module self-hosted visual laboratory inspired by the archived
  `SEGMENTED_SPACETIME` demo, Starmaps and current metric sources;
- added eight scoped, lazy-loaded figures from `ssz-paper-plots`;
- generated a safe snapshot of all 43 public repositories and a complete filtered
  catalogue of 31 public physics/mathematics repositories;
- added runtime-initialisation tests for the metric explorer and all visual modules.
- added a complete interactive atlas for 35 public-scope local physics and
  mathematics repositories, covering 18,720 repository files with key
  documents, results, test artefacts, image counts, languages and scope notes;
- removed the private research area from every published page, visualisation,
  catalogue and machine-readable dataset;
- added a gitignored local exclusion mechanism so inventory regeneration cannot
  silently republish private research sources.
# 2026-08-05 — Final visual polish

- Added reduced-motion-safe identity/orbit animation across the portal tabs.
- Corrected dark-mode contrast for the humorous QM-wink notice and its canvas palette.
- Verified the 47-public / 35-physics-mathematics / 38-local-atlas counts and complete 38/38 atlas coverage.
