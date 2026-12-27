# Segmented Spacetime Research Portal

[SSZ V31 · Plateauenergie, Virial und Fernfeld](ssz-v31.html)

[SSZ V30 · Lokale Masse und gewichtete Konzentration](ssz-v30.html)

[SSZ V29 · Potenzprofil und Hardy-Schranke](ssz-v29.html)

[Forschungsarchiv · 82 PDF-Dateien mit Suche und Prüfsummen](forschungsarchiv.html)

[SSZ V28 · Kritische Ladung und minimierende Folgen](ssz-v28.html)

[SSZ V27 · Gerichtete Geometrie, Plateau und Bahnstruktur](ssz-v27.html)

> **Scientific Provenance & Human Authorship:** [Scientific Provenance, Originality and Human Authorship — Carmen & Lino Casu](provenance.html) (live: https://error-wtf.github.io/ssz-research-portal/provenance.html · `error-wtf/beweise@53fd8b2`).

A static, provenance-first GitHub Pages portal for Segmented Spacetime (SSZ). It expands the supplied `ssz_forschungs_dashboard_v2.html` design into an English research site without a framework, database or backend. LaTeX source material may be analysed, while published equations are accessible HTML rather than a required TeX build.

**Live Pages:** [error-wtf.github.io/ssz-research-portal](https://error-wtf.github.io/ssz-research-portal/)

The self-hosted portal includes interactive Canvas and WebGL modules for metric geometry, observables, repository evidence and JIF counted phase. The dedicated JIF tab adds animated massive-system phasors, a detector-centred phase ledger, the public paper/timestamp notice and direct links to all four public JIF repositories. A separate QM wink tab presents the archived one-dimensional Schrödinger-style Easter egg as humour and explicitly not as scientifically validated evidence. The research archive also includes selected, clearly scoped figures from `ssz-paper-plots`.

## Green identity review · 26 December 2026

[Revision 4 PDF](assets/docs/RH_AUDIT_V4.pdf) · [Revision 4 lab](https://error-wtf.github.io/ssz-research-portal/green-v4.html) · [Proof and interval certificates](https://github.com/error-wtf/beweise/tree/a068da608dca95c78b9f27b8c6115f35a7fe7d8f/docs/rh-green-v4)

A doubly exponentially decaying comparison profile still has a nonreal Fourier zero. The actual zeta function is separated from zero on a specific rectangle at height 20π. The 12 Lean theorems check individual steps. The full analytic argument is documented separately.

The corrected orientation gives **equal energies at matching**. The claimed contradiction fails. The [mathematical report](research-audit/RH_ABSCHLUSS.md) derives the revised bounds and gives an explicit counterexample to the general inference. The Riemann hypothesis remains open.

[Interactive audit lab](https://error-wtf.github.io/ssz-research-portal/assets/media/ssz-audit.html) · [PDF in German](assets/docs/RH_AUDIT_V3.pdf) · [Reproduction and scope](research-audit/INTEGRITY_V3.md)

## Creators and licensing

Created by Carmen Wrede, Lino Casu, and Bingsi AI (AI research collaborator;
formerly the Hermes Agent, later the ChatGPT/Codex collaboration).

Carmen Wrede and Lino Casu are the human authors, responsible researchers and
legal rights holders. Bingsi AI is credited for research collaboration,
adversarial review, formula checking and documentation support; it is not
represented as a legal person or copyright holder.

The portal uses separate terms: source code is all rights reserved under
`LICENSE-CODE`, while manuscript and documentation materials are governed by
the Anti-Capitalist Software License v1.4 with all ungranted rights reserved.
See [`LICENSE.md`](LICENSE.md), [`AUTHORS.md`](AUTHORS.md) and [`NOTICE.md`](NOTICE.md).

## Riemann-Zeta proof candidate

The portal includes a dedicated linear menu page for the repository-internal
Weyl–Volterra / certified-Lyapunov proof candidate:

[rh-proof-candidate.html](rh-proof-candidate.html)

It explains the dependency chain and provides three responsive canvas
visualisations plus an animated proof-flow map. The scientific status remains
CANDIDATE_PROOF_COMPLETE_PENDING_INDEPENDENT_REVIEW; this is an explanatory
and reproducibility layer, not independent acceptance of RH.

## Proof Atlas and individual proof library

The public home page integrates a searchable Proof Atlas over the `beweise` source repository: seven mathematical domains, declaration/type/file/signature search, verification metrics, original-source links, direct and transitive dependency views, open research obligations, and links to individually curated proof pages. The separate [Proof Atlas](proof-atlas.html) provides the full module and graph view.

Curation is deliberately evidence-based. The authoritative current counts are generated in [`data/proof-atlas/manifest.json`](data/proof-atlas/manifest.json), [`data/proof-atlas/work-queue.json`](data/proof-atlas/work-queue.json), and [`data/proof-atlas/curation-index.json`](data/proof-atlas/curation-index.json); `proofs.html` renders them without a result cap. [`data/proof-atlas/source-coverage.json`](data/proof-atlas/source-coverage.json) records a fresh regeneration comparison against the source repository. Source-derived steppers and visualization suggestions are **not** counted as individual mathematical curation. A declaration reaches 14/14 only when its current source hash, elaborated kernel type, dependency/axiom evidence, declaration-specific explanation and derivation, independent review, individual player and visualization, and an HTTP-200 public content-hash check are all present. No completeness claim is made for the remaining declarations.

The individual records and their permanent pages are listed in the curation index; records with byte-identical sources may transparently share one HTML page, so record counts and HTML-page counts are reported separately. RH's unconditional arithmetic producer, the Poisson–Fourier branch, M1/T09, and the open SSZ physics obligations remain open. Conditional results, numerical illustrations, physical postulates, and individually verified mathematics remain distinct.

Regenerate and test from the portal repository root:

```bash
BEWEISE_REPO=../beweise-repo python3 scripts/build_proof_atlas.py
python3 scripts/build_atlas_queue.py
BEWEISE_REPO=../beweise-repo python3 scripts/ingest_kernel_and_run_worker.py
BEWEISE_REPO=../beweise-repo python3 scripts/check_source_coverage.py --check
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/check_scientific_integrity.py
node scripts/test_proof_atlas_utils.js
node --check assets/js/proof-atlas-utils.js
node --check assets/js/home-atlas.js
node --check assets/js/proof-atlas.js
node --check assets/js/proof-page.js
node --check assets/js/site.js
```

With the static server running, the versioned Chromium/Playwright browser test writes screenshots and a report to `.qa-output/` (gitignored):

```bash
python3 scripts/qa_proof_portal.py http://127.0.0.1:8000 .qa-output
python3 scripts/qa_elem_mellin_page.py http://127.0.0.1:8000 .qa-output/elem-mellin
python3 scripts/qa_proofs_library_page.py http://127.0.0.1:8000 .qa-output/proofs-library
```

Set `CHROMIUM_BIN` if Chromium is installed elsewhere. Public reachability is recorded separately only after checking the deployed URL and comparing its content hash with the versioned proof page.

## Run

```bash
python3 -m http.server 8000
```

Open `http://127.0.0.1:8000/`.

## Regenerate and validate

```bash
python3 scripts/inventory_files.py
python3 scripts/build_catalogs.py
python3 scripts/index_public_repositories.py
python3 scripts/validate_content.py
python3 scripts/check_links.py
python3 scripts/check_secrets.py
node scripts/test_physics.js
node scripts/test_jif.js
node scripts/test_page_guides.js
node scripts/test_explanation_coverage.js
node scripts/test_foundational_synthesis.js
node scripts/test_qubit_lab.js
```

The source inventory uses public, neutral project-relative path references. It never publishes local home-directory paths, credentials, or authenticated remote URLs.

`data/public-repositories-all.json` records the public repositories in the latest API snapshot. `data/public-research-repositories.json` selects the classified physics and mathematics projects. The generated browser catalogue needs no GitHub token.

## Scientific scope

The binding [scientific integrity policy](docs/SCIENTIFIC_INTEGRITY.md) requires an explicit eight-principle audit for every new or changed proof curation: Zero Fitting, Anti-Circularity, Independent Derivation, Fixed-Input Validation, Predictive Validation, No Post-hoc Adjustment, Independent Verification, and Falsification First. “Fitness” means mathematical and methodological soundness, never parameter fitting. New curations use review schema 2 with a scoped derivation verdict and a machine-readable evidence gold set; open P0/P1 findings block `verified`. Pure mathematics may mark predictive validation as not applicable, but must not claim empirical prediction.

SSZ is treated as a mathematically concrete and falsifiable strong-field research programme, not as a completed or empirically confirmed fundamental theory. The P0 correction has priority: finite horizon time dilation is retained, while complete central regularity and singularity freedom are not claimed.
