# Semantic Theorem Audit — All 213 Dual-Nanoda Theorems (60 Lean 4.35.0-rc4 Modules)

**Human Research Authors:** Carmen Casu & Lino Philipp Casu
**Anti-Inflation Policy:** Kernel acceptance does NOT equate to fundamental physical proof. All 213 dual-Nanoda theorems are retained and classified conservatively into Classes A–F.
**RH-Equivalent External Imports Found:** `0` (checked across all 60 `.lean` files).

## Class Summary

| Class | Count | Meaning |
|---|---:|---|
| **A** | 46 | Fundamental analytic, number-theoretic, or operator theorem proved in general over Mathlib types (Nat/Int/Real/Complex, ArithmeticFunction.moebius, HasDerivAt, Nat.iterate, Finset induction). |
| **B** | 103 | General mathematical helper lemma (universal algebraic, ring/field, monotonicity, support, sign, or inequality identity). |
| **C** | 32 | Model-dependent physical/algebraic implication whose continuum derivation (action variation, Lebesgue integral, PNT, Montgomery-Vaughan, or statistical distribution) sits outside the Lean proof. |
| **D** | 8 | Numerical assertion or abstract-scalar existential witness (e.g. norm_num check or ∃ witness). Proves logical consistency or arithmetic only — NOT physical ghost freedom or statistical equivalence. |
| **E** | 15 | Consistency, provenance, or honesty-status ledger invariant (typically proved via decide/rfl). |
| **F** | 9 | Conditional reduction with explicit open hypotheses (e.g. assuming an unproved producer or zero-free half-strip). |

## Breakdown by Suite

| Suite | A | B | C | D | E | F | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| V37-V50 | 5 | 24 | 13 | 0 | 4 | 0 | **46** |
| V51-V55 | 0 | 1 | 5 | 1 | 1 | 0 | **8** |
| V56-V70 & PTATG IX-X | 12 | 60 | 11 | 7 | 5 | 3 | **98** |
| PTATG XI-XXXII | 13 | 14 | 3 | 0 | 2 | 2 | **34** |
| PTATG XXXIII | 6 | 0 | 0 | 0 | 1 | 1 | **8** |
| PTATG XXXIV-XXXVIII | 10 | 4 | 0 | 0 | 2 | 3 | **19** |

## PTATG XI–XXXII Abstraction Gap Audit

### Genuinely formalized in Lean 4.35.0-rc4
- Dirichlet convolution (altSign * ArithmeticFunction.moebius)(n) = δ_{n,1} - 2δ_{n,2} and divided form for ALL n : ℕ
- Alternating partial sum ∑_{k<m} (-1)^k = 1_{Odd m} for ALL m : ℕ
- Pointwise causal kernel etaKernel bounds 0 ≤ k(t) ≤ e^{-t} and weighted bounds for ALL σ, t : ℝ
- Prime logarithmic translation group action and iterated scale commutator ad_x^k(𝒯_d) = (ln d)^k 𝒯_d for ALL k : ℕ
- Finite-sum von Mangoldt moment split, dyadic telescoping, and conditional contraction product induction
- Infinite recursive B-spline telescoping ∑_{j=1}^m L/(j(j+1)) = L(1-1/(m+1)), cutoff j ≤ √(Lt/8) ⇒ a_j t ≥ 4, and 2^{-J} ≤ 2 exp(-c_L √t)
- SSZ discrete compression law ln((n+1)/n) = ln(1 + e^{-ln n}) and squeeze 1/(n+1) < ln(1+1/n) < 1/n for ALL n ≥ 1

### Still external / unformalized / OPEN
- Lebesgue integrals ∫_0^∞, convolution integral k * g = h, and L² isometry / Plancherel
- Infinite convolution limit B_∞ ∈ C_c^∞([0,L]) and complex infinite product Q(z) nonvanishing
- Classical literature theorems: PNT, Mertens/Vinogradov-Korobov, Montgomery-Vaughan, Paley-Wiener, Littlewood
- Uniformity in N/U of the analytic Volterra tail integral ∫_U^∞ (k*g_U)(t) e^{-z_ρ t} dt
- Unconditional low-frequency producer (|t| ≤ O_δ((ln N)^{1+δ})) and unconditional Volterra stability sup_U J_σ(U) < ∞ (STRICTLY OPEN)

## Specifically Flagged Non-Substantive Theorems (External Review 2026-12-28)
- **`SSZ.V56.Constraints.nec_violation_does_not_imply_ghost`** → **Class D** (abstract existential witness `⟨-1, 0, 1⟩`; does NOT prove physical ghost freedom).
- **`SSZ.V59.Identifiability.nicer_elongated_indistinguishable`** → **Class D** (`|(-0.43)| < 4` via `norm_num`; does NOT prove statistical model equivalence).
- **`SSZ.V56.Causal.kessence_concavity_nogo`** → **Class C** (general algebraic equivalence; continuum action derivation is outside Lean).

## Full 213-Theorem Classification Table

| Class | Suite | Module:Line | Theorem | Semantic Note |
|---|---|---|---|---|
| **C** | V37-V50 | `V37Geometry:35` | `SSZ.V37.areal_redshift_leading` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **C** | V37-V50 | `V37Geometry:17` | `SSZ.V37.hessian_eigenvalues_pos` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V37-V50 | `V37Geometry:23` | `SSZ.V37.iso_A_diff_leading` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V37Geometry:29` | `SSZ.V37.iso_B_diff_leading` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **C** | V37-V50 | `V37Geometry:11` | `SSZ.V37.metric_product_one` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V37-V50 | `V39Action:33` | `SSZ.V39.hamiltonian_nonneg` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V39Action:25` | `SSZ.V39.kinetic_pos` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V39Action:21` | `SSZ.V39.static_recovery` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **C** | V37-V50 | `V39Action:44` | `SSZ.V39.v38_static_radial_superluminal` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V37-V50 | `V39Action:53` | `SSZ.V39.v39_static_transverse_bounds` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V40Stability:44` | `SSZ.V40.factorized_density_pos` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V40Stability:35` | `SSZ.V40.ground_state_factorization` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V40Stability:28` | `SSZ.V40.jacobi_mode_lower_bound` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **C** | V37-V50 | `V40Stability:19` | `SSZ.V40.scaling_invariant_gradient` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V37-V50 | `V40Stability:13` | `SSZ.V40.second_variation_algebraic` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V41Polytrope:30` | `SSZ.V41.active_source_pos` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **A** | V37-V50 | `V41Polytrope:20` | `SSZ.V41.enthalpy_log_deriv` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **C** | V37-V50 | `V41Polytrope:11` | `SSZ.V41.polytrope_sources` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V37-V50 | `V42ExteriorBound:22` | `SSZ.V42.exterior_factor_pos` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **C** | V37-V50 | `V42ExteriorBound:12` | `SSZ.V42.flux_ratio_bound` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V37-V50 | `V42ExteriorBound:33` | `SSZ.V42.mass_bracket_upper_ge_lower` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **A** | V37-V50 | `V43Rotation:11` | `SSZ.V43.frame_dragging_antiderivative` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **A** | V37-V50 | `V43Rotation:42` | `SSZ.V43.lane_emden_inertia_integral` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **A** | V37-V50 | `V43Rotation:26` | `SSZ.V43.lane_emden_mass_integral` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **B** | V37-V50 | `V43Rotation:70` | `SSZ.V43.lane_emden_moment_ratio` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **C** | V37-V50 | `V44WaveSector:25` | `SSZ.V44.scalar_flux_nonneg` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **C** | V37-V50 | `V44WaveSector:20` | `SSZ.V44.scalar_tidal_plane_wave` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V37-V50 | `V44WaveSector:14` | `SSZ.V44.tensor_luminal_iff` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V44WaveSector:11` | `SSZ.V44.tensor_speed_sq_pos` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **E** | V37-V50 | `V45Constraints:11` | `SSZ.V45.dof_counts` | Decidable/definitional consistency check (decide/rfl). |
| **C** | V37-V50 | `V45Constraints:18` | `SSZ.V45.eh_m1_hamiltonian_obstruction` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V37-V50 | `V45Constraints:27` | `SSZ.V45.relational_time_unit_norm` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V46Hyperbolicity:30` | `SSZ.V46.char_at_lightcone` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **C** | V37-V50 | `V46Hyperbolicity:18` | `SSZ.V46.spatial_pos_def_iff` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **C** | V37-V50 | `V46Hyperbolicity:36` | `SSZ.V46.v39_dynamic_superluminal_root` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V37-V50 | `V47Cosmology:33` | `SSZ.V47.dust_bounce_bound` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V47Cosmology:26` | `SSZ.V47.dust_first_integral_conserved` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **C** | V37-V50 | `V47Cosmology:49` | `SSZ.V47.homogeneous_stability_iff` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **A** | V37-V50 | `V47Cosmology:11` | `SSZ.V47.vacuum_Z_second_deriv` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **B** | V37-V50 | `V48Fisher:17` | `SSZ.V48.clustering_reduces_neff` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V48Fisher:25` | `SSZ.V48.D2_anti_mono_rho` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V37-V50 | `V48Fisher:12` | `SSZ.V48.prompt_benchmark_20_0p2` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **E** | V37-V50 | `V49ProofGraph:29` | `SSZ.V49.obstructed_not_closed` | Status / honesty ledger invariant (decide/rfl check). Preserves open-obligation transparency; not a physical or analytic proof. |
| **E** | V37-V50 | `V49ProofGraph:35` | `SSZ.V49.open_not_closed` | Status / honesty ledger invariant (decide/rfl check). Preserves open-obligation transparency; not a physical or analytic proof. |
| **B** | V37-V50 | `V50Consolidated:44` | `SSZ.V50.consolidated_core_highlights` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **E** | V37-V50 | `V50Consolidated:71` | `SSZ.V50.v50_not_yet_fully_closed` | Status / honesty ledger invariant (decide/rfl check). Preserves open-obligation transparency; not a physical or analytic proof. |
| **C** | V51-V55 | `V51V55PostClosure:18` | `SSZ.V51V55.v51_exp_metric_phantom_nec_violation` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **C** | V51-V55 | `V51V55PostClosure:31` | `SSZ.V51V55.v51_v33_static_superluminal` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **C** | V51-V55 | `V51V55PostClosure:43` | `SSZ.V51V55.v51_quad_kessence_obstruction` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **C** | V51-V55 | `V51V55PostClosure:62` | `SSZ.V51V55.v51_dbi_globally_causal` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **D** | V51-V55 | `V51V55PostClosure:77` | `SSZ.V51V55.v52_psr_j0737_2pn_diff_exact` | Exact rational/numeric arithmetic check on the tabulated PSR J0737-3039A/B 2PN shift; orbital EOM derivation is outside Lean. |
| **C** | V51-V55 | `V51V55PostClosure:85` | `SSZ.V51V55.v53_curvature_k_minus_quarter_1pn_scaling` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V51-V55 | `V51V55PostClosure:94` | `SSZ.V51V55.v55_haar_markov_singleton_barrier` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **E** | V51-V55 | `V51V55PostClosure:140` | `SSZ.V51V55.v55_post_v50_five_frontiers_not_closed` | Status / honesty ledger invariant (decide/rfl check). Preserves open-obligation transparency; not a physical or analytic proof. |
| **B** | V56-V70 & PTATG IX-X | `V56CovariantSegmentationAction:13` | `SSZ.V56.Action.endpoint_transport_trivial_holonomy` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **C** | V56-V70 & PTATG IX-X | `V56CovariantSegmentationAction:19` | `SSZ.V56.Action.kinetic_density_metric_reconstruction` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **C** | V56-V70 & PTATG IX-X | `V56CovariantSegmentationAction:59` | `SSZ.V56.Action.exponential_static_action_obstruction` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **C** | V56-V70 & PTATG IX-X | `V56CausalCharacteristics:14` | `SSZ.V56.Causal.kessence_concavity_nogo` | General algebraic equivalence 1 + 2*X*P_XX/P_X ≤ 1 ↔ P_XX ≥ 0 for X < 0, P_X > 0. Derivation of c_r² from the full covariant k-essence action is outside this Lean module. |
| **C** | V56-V70 & PTATG IX-X | `V56CausalCharacteristics:34` | `SSZ.V56.Causal.dbi_both_branches_causal` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **C** | V56-V70 & PTATG IX-X | `V56ConstraintPropagation:13` | `SSZ.V56.Constraints.dual_euler_bilinear_invariance` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **D** | V56-V70 & PTATG IX-X | `V56ConstraintPropagation:26` | `SSZ.V56.Constraints.nec_violation_does_not_imply_ghost` | Abstract existential witness ⟨-1, 0, 1⟩ showing logical compatibility of ρ_eff+p_r < 0 and Q_S > 0. Does NOT derive Q_S from a physical SSZ action or prove ghost freedom. |
| **C** | V56-V70 & PTATG IX-X | `V56ConstraintPropagation:31` | `SSZ.V56.Constraints.phantom_vs_canonical_ricci_sign` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **D** | V56-V70 & PTATG IX-X | `V57RelationalTwoBody:13` | `SSZ.V57.TwoBody.buchdahl_m1_metric_coefficients` | Numeric assertion verified by norm_num. Checks arithmetic consistency only — does not prove underlying continuum physics or statistics. |
| **C** | V56-V70 & PTATG IX-X | `V57RelationalTwoBody:24` | `SSZ.V57.TwoBody.def_phantom_universal_coupling_nogo` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **C** | V56-V70 & PTATG IX-X | `V57RelationalTwoBody:36` | `SSZ.V57.TwoBody.def_1pn_periastron_factor` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **C** | V56-V70 & PTATG IX-X | `V57MassRatioClosure:13` | `SSZ.V57.MassRatio.symmetric_mass_ratio_bound` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V56-V70 & PTATG IX-X | `V57MassRatioClosure:25` | `SSZ.V57.MassRatio.m1_2pn_mass_ratio_coefficient` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **D** | V56-V70 & PTATG IX-X | `V57MassRatioClosure:36` | `SSZ.V57.MassRatio.poincare_2pn_k5_mixed_check` | Numeric assertion verified by norm_num. Checks arithmetic consistency only — does not prove underlying continuum physics or statistics. |
| **B** | V56-V70 & PTATG IX-X | `V57MassRatioClosure:45` | `SSZ.V57.MassRatio.fokker_g3_adm_minus_flat` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V57InvariantObservables:14` | `SSZ.V57.Observables.testmass_3pn_circular_delta` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V57InvariantObservables:22` | `SSZ.V57.Observables.eccentricity_2pn_m1_minus_gr_invariant` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V57InvariantObservables:31` | `SSZ.V57.Observables.null_4pm_scattering_deltas` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V57InvariantObservables:40` | `SSZ.V57.Observables.eos_span_dominates_signal` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V58UniversalSegmentationScale:12` | `SSZ.V58.Scale.log_segmentation_composition` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **C** | V56-V70 & PTATG IX-X | `V58UniversalSegmentationScale:23` | `SSZ.V58.Scale.m1_geometric_compactness_identity` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V56-V70 & PTATG IX-X | `V58UniversalSegmentationScale:36` | `SSZ.V58.Scale.sagnac_inverse_segmentation` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **D** | V56-V70 & PTATG IX-X | `V58TetrahedralGeometry:32` | `SSZ.V58.Tetra.phase_relative_projector` | Numeric assertion verified by norm_num. Checks arithmetic consistency only — does not prove underlying continuum physics or statistics. |
| **D** | V56-V70 & PTATG IX-X | `V58TetrahedralGeometry:42` | `SSZ.V58.Tetra.tetrahedral_gram_reconstruction` | Numeric assertion verified by norm_num. Checks arithmetic consistency only — does not prove underlying continuum physics or statistics. |
| **A** | V56-V70 & PTATG IX-X | `V58TetrahedralGeometry:53` | `SSZ.V58.Tetra.tetrahedral_moments_1_2_3` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **A** | V56-V70 & PTATG IX-X | `V58TetrahedralGeometry:66` | `SSZ.V58.Tetra.tetrahedral_t4_not_isotropic_but_t2_sq_is` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **A** | V56-V70 & PTATG IX-X | `V58TetrahedralGeometry:80` | `SSZ.V58.Tetra.golden_recursion_eigenvalue` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **B** | V56-V70 & PTATG IX-X | `V58ScalingClassification:13` | `SSZ.V58.Classification.algebraic_riemann_forces_1pn` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V58ScalingClassification:22` | `SSZ.V58.Classification.kretschmann_beta_violation_bound` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V58ScalingClassification:28` | `SSZ.V58.Classification.zero_gravity_exponent_window` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **C** | V56-V70 & PTATG IX-X | `V58ScalingClassification:36` | `SSZ.V58.Classification.tidal_overlap_blocks_monotone_separation` | Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module. |
| **B** | V56-V70 & PTATG IX-X | `V58V67HarmonicDispersion:16` | `SSZ.V58V67.Harmonic.laplacian_H4_eq_zero` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V58V67HarmonicDispersion:25` | `SSZ.V58V67.Harmonic.lambda_minus_oh2_harmonic_decomp` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **A** | V56-V70 & PTATG IX-X | `V58V67HarmonicDispersion:33` | `SSZ.V58V67.Harmonic.icosahedron_H4_average_zero` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **B** | V56-V70 & PTATG IX-X | `V59ForwardModelIntegrity:13` | `SSZ.V59.Integrity.cash_deviance_term_nonneg` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V59ForwardModelIntegrity:28` | `SSZ.V59.Integrity.cash_deviance_term_eq_zero_self` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V59ForwardModelIntegrity:33` | `SSZ.V59.Integrity.tukey_normalization_preserves_order` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V59BlindPredictionProtocol:22` | `SSZ.V59.Blind.tuned_prediction_rejected` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V59BlindPredictionProtocol:28` | `SSZ.V59.Blind.late_commitment_rejected` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V59BlindPredictionProtocol:34` | `SSZ.V59.Blind.s2_2034_protocol_admissible` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V59ObservableIdentifiability:13` | `SSZ.V59.Identifiability.exact_nuisance_degeneracy` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V59ObservableIdentifiability:20` | `SSZ.V59.Identifiability.below_two_sigma_indistinguishable` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **D** | V56-V70 & PTATG IX-X | `V59ObservableIdentifiability:25` | `SSZ.V59.Identifiability.nicer_elongated_indistinguishable` | Scalar arithmetic check |(-0.43)| < 4 via norm_num. Does NOT prove statistical model equivalence or justify a 2σ Cash-deviance threshold. |
| **A** | V56-V70 & PTATG IX-X | `V60ArithmeticPointwiseControl:15` | `SSZ.V60.Pointwise.rkhs_weighted_sobolev_ge_l1_sq` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **B** | V56-V70 & PTATG IX-X | `V60ArithmeticPointwiseControl:35` | `SSZ.V60.Pointwise.moebius_prime_torus_translation` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V60ArithmeticPointwiseControl:41` | `SSZ.V60.Pointwise.haar_norm_sign_blindness` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V60DirectedMoebiusCorrelation:12` | `SSZ.V60.Correlation.fourier_support_cauchy_schwarz` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V60DirectedMoebiusCorrelation:20` | `SSZ.V60.Correlation.directed_vs_undirected_gap` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V60DirectedMoebiusCorrelation:30` | `SSZ.V60.Correlation.exact_prime_sector_split` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V60PrimeTorusProducer:14` | `SSZ.V60.Producer.bspline_cl1_closed_form` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **E** | V56-V70 & PTATG IX-X | `V60PrimeTorusProducer:37` | `SSZ.V60.Producer.standalone_ptatg_rh_remains_open` | Status / honesty ledger invariant (decide/rfl check). Preserves open-obligation transparency; not a physical or analytic proof. |
| **D** | V56-V70 & PTATG IX-X | `V61V70RelationalArchitecture:27` | `SSZ.V61V70.v61_hadamard_lorentz_pullback` | Numeric assertion verified by norm_num. Checks arithmetic consistency only — does not prove underlying continuum physics or statistics. |
| **B** | V56-V70 & PTATG IX-X | `V61V70RelationalArchitecture:40` | `SSZ.V61V70.v61_pair_null_selects_lorentz` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V61V70RelationalArchitecture:48` | `SSZ.V61V70.v62_quarter_phase_return` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V61V70RelationalArchitecture:55` | `SSZ.V61V70.v63_discrete_u1_gauge_invariant` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V61V70RelationalArchitecture:60` | `SSZ.V61V70.v64_discrete_flux_conservation` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V61V70RelationalArchitecture:72` | `SSZ.V61V70.v66_m1_exponential_throat_min` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **A** | V56-V70 & PTATG IX-X | `V61V70RelationalArchitecture:89` | `SSZ.V61V70.v70_holonomy_trace_invariant` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **B** | V56-V70 & PTATG IX-X | `V61V70RelationalArchitecture:98` | `SSZ.V61V70.ptatg_bspline_mellin_nonvanishing` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **A** | V56-V70 & PTATG IX-X | `V61TraversalNullSelection:19` | `SSZ.V61.PairNull.pair_eval_eq_2a_plus_4b` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **B** | V56-V70 & PTATG IX-X | `V61TraversalNullSelection:25` | `SSZ.V61.PairNull.pair_null_uniquely_selects_lorentz` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `V61TraversalNullSelection:38` | `SSZ.V61.PairNull.six_hadamard_pair_images_null` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGWeightedCorrelationKernel:13` | `PTATG.Kernel.corr_kernel_symmetry_and_cs` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGWeightedCorrelationKernel:18` | `PTATG.Kernel.corr_kernel_compact_support` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGWeightedCorrelationKernel:35` | `PTATG.Kernel.near_freq_band_iff` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGScaleEnergyIdentity:13` | `PTATG.ScaleEnergy.exact_diag_offdiag_split` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGScaleEnergyIdentity:30` | `PTATG.ScaleEnergy.finite_scale_energy_nonneg` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGScaleEnergyIdentity:36` | `PTATG.ScaleEnergy.one_sided_offdiag_suffices` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **A** | V56-V70 & PTATG IX-X | `PTATGDiagonalEulerProduct:13` | `PTATG.Diagonal.diagonal_squarefree_summable` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **B** | V56-V70 & PTATG IX-X | `PTATGDiagonalEulerProduct:31` | `PTATG.Diagonal.diagonal_nonneg` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGOffDiagonalProducer:13` | `PTATG.OffDiagonal.shift_band_R_5_over_4` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGOffDiagonalProducer:18` | `PTATG.OffDiagonal.shift_reconstruct` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGOffDiagonalProducer:28` | `PTATG.OffDiagonal.uniform_scale_energy_of_offdiag` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **A** | V56-V70 & PTATG IX-X | `PTATGDyadicScaleEnergy:13` | `PTATG.Dyadic.dyadic_weight_sandwich` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **A** | V56-V70 & PTATG IX-X | `PTATGDyadicScaleEnergy:25` | `PTATG.Dyadic.dyadic_subpoly_implies_summable` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **B** | V56-V70 & PTATG IX-X | `PTATGLiouvilleConvolution:13` | `PTATG.Liouville.liouville_factor_pair_same_sign` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGLiouvilleConvolution:19` | `PTATG.Liouville.truncated_conv_eq_lambda_times_nonneg` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGLiouvilleConvolution:35` | `PTATG.Liouville.mu_conv_mu_prime_power` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGFullConvolutionTransfer:15` | `PTATG.ConvolutionTransfer.convolution_cutoff_exact_partition` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGFullConvolutionTransfer:38` | `PTATG.ConvolutionTransfer.tail_empty_when_above_sqrt` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGMellinHolomorphy:13` | `PTATG.Mellin.L_W_ne_zero_of_re_lt_one` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGMellinHolomorphy:33` | `PTATG.Mellin.zeta_ne_zero_of_mellin_identity` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **E** | V56-V70 & PTATG IX-X | `PTATGStandaloneClosure:41` | `PTATG.StandaloneClosure.standalone_ptatg_not_prematurely_closed` | Decidable/definitional consistency check (decide/rfl). |
| **B** | V56-V70 & PTATG IX-X | `PTATGPrimitiveCorrelation:13` | `PTATG.Primitive.primitive_ratio_and_sign` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGPrimitiveCorrelation:28` | `PTATG.Primitive.common_factor_weight_nonneg` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **A** | V56-V70 & PTATG IX-X | `PTATGCoprimeEulerFactor:12` | `PTATG.CoprimeEuler.G_sigma_summable` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **B** | V56-V70 & PTATG IX-X | `PTATGCoprimeEulerFactor:30` | `PTATG.CoprimeEuler.G_sigma_tail_integral_formula` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGWeightedPlancherel:13` | `PTATG.Plancherel.window_plancherel_decay_exponent` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **B** | V56-V70 & PTATG IX-X | `PTATGWeightedPlancherel:22` | `PTATG.Plancherel.spectral_weight_nonneg` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **F** | V56-V70 & PTATG IX-X | `PTATGUniformTruncation:13` | `PTATG.UniformTruncation.unconditional_eps_gt_half_integrable` | Conditional reduction theorem depending on explicit unproved hypotheses (e.g. open producer or zero-free half-strip). |
| **B** | V56-V70 & PTATG IX-X | `PTATGUniformTruncation:22` | `PTATG.UniformTruncation.fatou_step_finite_bound` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **A** | V56-V70 & PTATG IX-X | `PTATGMultiscaleRecursion:13` | `PTATG.Multiscale.multiscale_linear_growth_bound` | Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra). |
| **B** | V56-V70 & PTATG IX-X | `PTATGOffDiagonalClosure:13` | `PTATG.OffDiagonalClosure.offdiag_bound_iff_energy_bound` | General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain. |
| **F** | V56-V70 & PTATG IX-X | `PTATGFinalMellinTransfer:13` | `PTATG.FinalMellinTransfer.functional_eq_forces_critical_line` | Conditional reduction theorem depending on explicit unproved hypotheses (e.g. open producer or zero-free half-strip). |
| **F** | V56-V70 & PTATG IX-X | `PTATGStandaloneRiemannHypothesis:27` | `PTATG.StandaloneRH.conditional_rh_of_no_right_zeros` | Conditional reduction theorem depending on explicit unproved hypotheses (e.g. open producer or zero-free half-strip). |
| **E** | V56-V70 & PTATG IX-X | `PTATGStandaloneRiemannHypothesis:60` | `PTATG.StandaloneRH.ptatg_ix_x_standalone_rh_remains_open` | Status / honesty ledger invariant (decide/rfl check). Preserves open-obligation transparency; not a physical or analytic proof. |
| **E** | V56-V70 & PTATG IX-X | `V56V60ConsolidatedClosure:72` | `SSZ.V56V60.Consolidated.v56_v60_honest_open_obligations` | Status / honesty ledger invariant (decide/rfl check). Preserves open-obligation transparency; not a physical or analytic proof. |
| **E** | V56-V70 & PTATG IX-X | `V56V60ConsolidatedClosure:82` | `SSZ.V56V60.Consolidated.master_and_ptatg_ix_x_agree_standalone_open` | Status / honesty ledger invariant (decide/rfl check). Preserves open-obligation transparency; not a physical or analytic proof. |
| **B** | PTATG XI-XXXII | `PTATGPrimeTranslation:21` | `PTATG.PrimeTranslation.logTrans_mul` | General group-action identity 𝒯_a(𝒯_b f) = 𝒯_{ab} f for a,b > 0 via Real.log_mul. |
| **B** | PTATG XI-XXXII | `PTATGPrimeTranslation:30` | `PTATG.PrimeTranslation.logTrans_comm` | Commutativity of prime/integer logarithmic translations for all a,b > 0. |
| **A** | PTATG XI-XXXII | `PTATGPrimeTranslation:38` | `PTATG.PrimeTranslation.scale_commutator_logTrans` | Exact operator commutator [x, 𝒯_d] f = (ln d) 𝒯_d f proved for arbitrary f : ℝ → ℝ and d : ℕ. |
| **A** | PTATG XI-XXXII | `PTATGPrimeTranslation:49` | `PTATG.PrimeTranslation.iterated_ad_logTrans` | Exact iterated commutator ad_x^k(𝒯_d) f = (ln d)^k 𝒯_d f proved by induction on k : ℕ using Nat.iterate. |
| **B** | PTATG XI-XXXII | `PTATGPrimeTranslation:68` | `PTATG.PrimeTranslation.euler_energy_balance` | Algebraic energy-step identity for abstract real scalars representing ‖F_{y,N}‖², ‖F_{y,N/p}‖², and cross-term C(p,N); L² inner-product integral is not formalized. |
| **B** | PTATG XI-XXXII | `PTATGPrimeTranslation:74` | `PTATG.PrimeTranslation.global_euler_energy_step` | Unitary special case of algebraic energy balance with abstract scalar norms; L² isometry of 𝒯_p is not formalized in Lean. |
| **A** | PTATG XI-XXXII | `PTATGPrimeTranslation:81` | `PTATG.PrimeTranslation.von_mangoldt_moment_split` | Finite-sum identity x·f_j + f_{j+1} = ∑_n c_n (ln n) W(ln n - x) for arbitrary Finset ℕ, c, W. |
| **B** | PTATG XI-XXXII | `PTATGPrimeTranslation:91` | `PTATG.PrimeTranslation.earlier_scale_strict` | Strict ordering x - ln d ≤ x - ln 2 < x for all d ≥ 2. |
| **A** | PTATG XI-XXXII | `PTATGPrimeTranslation:100` | `PTATG.PrimeTranslation.dyadic_block_telescope` | Exact finite telescoping E_K = E_0 + ∑_{j<K} R_j proved by induction for arbitrary step sequences; prime-block L² realization is external. |
| **F** | PTATG XI-XXXII | `PTATGPrimeTranslation:113` | `PTATG.PrimeTranslation.conditional_contraction_product` | Conditional induction M_K ≤ M_0 ∏_{j<K} (1 + a_j + b_j). Assumes unproved uniform cross-term bound -2p^{-σ}C(p,N) ≤ b_p M(p⁻). |
| **A** | PTATG XI-XXXII | `PTATGSectorAndMoments:18` | `PTATG.SectorAndMoments.large_prime_exceeds_cofactor` | Proves X^{1-θ} ≤ p and m < p from X ≤ p*m, m ≤ X^θ, θ < 1/2, X > 1 via Real.rpow inequalities. |
| **B** | PTATG XI-XXXII | `PTATGSectorAndMoments:39` | `PTATG.SectorAndMoments.sector_opposite_leading_term` | Algebraic subtraction T_W - L = -(c/ℓ³) under hL, hT=0; PNT asymptotic and Mertens decay are external. |
| **B** | PTATG XI-XXXII | `PTATGSectorAndMoments:46` | `PTATG.SectorAndMoments.ptatg_xiii_exact_C0_C1` | Exact binomial/linear identity C_0 = 2 and C_1 = 6(γ - 2(ln R/4)) = 6γ - 3 ln R for all real γ, ln R; Stieltjes integral expansion is external. |
| **A** | PTATG XI-XXXII | `PTATGSectorAndMoments:55` | `PTATG.SectorAndMoments.neg_deriv_inv_sq` | Exact calculus proof HasDerivAt (x ↦ -(x+t)^{-2}) (2/(L+t)^3) L for L+t > 0; differentiation under the B-spline integral is external. |
| **B** | PTATG XI-XXXII | `PTATGSectorAndMoments:71` | `PTATG.SectorAndMoments.ptatg_xvi_global_moments` | Linear coefficient extraction (M0, M1, M2) = (0, 0, -2) from scalar hypotheses; dominated convergence & Mellin integral are external. |
| **B** | PTATG XI-XXXII | `PTATGSectorAndMoments:77` | `PTATG.SectorAndMoments.ptatg_xvi_taylor_coeff` | Exact polynomial expansion (-z(1+2az))(z(1-γz)) = -z² + (γ-2a)z³ + 2aγz⁴ over ℝ. |
| **C** | PTATG XI-XXXII | `PTATGSectorAndMoments:84` | `PTATG.SectorAndMoments.off_axis_growth_exponent` | Linear exponent inequality β > 1/2 ⇒ 2β-1 > 0 and 2(β-(1/2+ε)) > 0; Mellin pole contradiction requires external holomorphy transfer. |
| **C** | PTATG XI-XXXII | `PTATGHighFreqAndSpline:24` | `PTATG.HighFreqAndSpline.arbitrary_spline_alpha_balance` | Exact exponent balance α = 1/(2(r-1)) ⇒ (3-2r)α < 0 and (2-2σ)+(2-2r)α < 0 for all r ≥ 2, σ > 1/2; Montgomery-Vaughan mean value theorem is external. |
| **A** | PTATG XI-XXXII | `PTATGHighFreqAndSpline:44` | `PTATG.HighFreqAndSpline.infinite_bspline_telescoping` | Exact telescoping ∑_{j<m} L/((j+1)(j+2)) = L(1 - 1/(m+1)) proved by induction for all m : ℕ, L : ℝ; infinite convolution B_∞ limit is external. |
| **A** | PTATG XI-XXXII | `PTATGHighFreqAndSpline:59` | `PTATG.HighFreqAndSpline.infinite_bspline_factor_half` | Exact cutoff proof 1 ≤ j ≤ √(Lt/8) ⇒ a_j t ≥ 4 and 2/(a_j t) ≤ 1/2; complex contour factor bound |q_j| ≤ 2/(a_j|t|) is external. |
| **A** | PTATG XI-XXXII | `PTATGHighFreqAndSpline:89` | `PTATG.HighFreqAndSpline.stretched_exp_from_floor_J` | Exact exponential inequality 2^{-J} ≤ 2 exp(-(ln 2)√(L/8) √t) for all J ≥ √(Lt/8) - 1; uniform infinite product convergence is external. |
| **B** | PTATG XI-XXXII | `PTATGHighFreqAndSpline:111` | `PTATG.HighFreqAndSpline.delta_family_factor_ge_four` | Exact inequality j^{1+δ} ≤ Lt/(4ζ(1+δ)) ⇒ a_j^{(δ)} t ≥ 4; existence of ζ(1+δ) and infinite product are external. |
| **C** | PTATG XI-XXXII | `PTATGHighFreqAndSpline:124` | `PTATG.HighFreqAndSpline.short_shift_and_large_gcd_exponents` | Exact rpow exponent identities X^ε X^{-2ε} = X^{-ε} and X^{1-2ε}/X^{1-ε} = X^{-ε}; pair-counting sum O(XH) and O(X²/d²) are external. |
| **B** | PTATG XI-XXXII | `PTATGHighFreqAndSpline:132` | `PTATG.HighFreqAndSpline.positive_coeff_growth_exponent` | Inequality σ < 1 ⇒ 2 - 2σ > 0; squarefree counting asymptotic Q(x) = (6/π²)x + O(√x) is external. |
| **B** | PTATG XI-XXXII | `PTATGEtaCausalVolterra:32` | `PTATG.EtaCausalVolterra.altSign_eq_one_sub_two_even` | Exact decomposition a(n) = (-1)^{n-1} = 1 - 2·1_{2|n} for all n ≥ 1. |
| **A** | PTATG XI-XXXII | `PTATGEtaCausalVolterra:38` | `PTATG.EtaCausalVolterra.eta_dirichlet_conv_eq` | Unconditional theorem over Mathlib ArithmeticFunction.moebius: (altSign * μ)(n) = δ_{n,1} - 2δ_{n,2} proved for ALL n : ℕ via divisor bijection. |
| **A** | PTATG XI-XXXII | `PTATGEtaCausalVolterra:129` | `PTATG.EtaCausalVolterra.eta_dirichlet_conv_div_n` | Divided form ((altSign * μ)(n) : ℝ)/n = δ_{n,1} - δ_{n,2} for ALL n : ℕ. |
| **A** | PTATG XI-XXXII | `PTATGEtaCausalVolterra:140` | `PTATG.EtaCausalVolterra.alt_partial_sum` | Exact alternating partial sum ∑_{k<m} (-1)^k = 1_{Odd m} proved by induction for ALL m : ℕ. |
| **B** | PTATG XI-XXXII | `PTATGEtaCausalVolterra:161` | `PTATG.EtaCausalVolterra.etaKernel_bounds` | Pointwise kernel bound 0 ≤ k(t) ≤ e^{-t} for ALL t : ℝ (exact definition using Nat.floor (Real.exp t)). |
| **B** | PTATG XI-XXXII | `PTATGEtaCausalVolterra:169` | `PTATG.EtaCausalVolterra.weighted_etaKernel_bounds` | Weighted kernel bound 0 ≤ e^{(1-σ)t} k(t) ≤ e^{-σt} for ALL σ, t : ℝ. |
| **F** | PTATG XI-XXXII | `PTATGEtaCausalVolterra:183` | `PTATG.EtaCausalVolterra.ptatg_xxxii_off_axis_lower_bound` | Algebraic derivation (β²σ/2) h_abs² e^{2(β-σ)U} ≤ J from the tail hypothesis h_abs/2 ≤ (e^{-(β-σ)U}/(β√(2σ))) √J. The Volterra integral equation k*g=h, Cauchy-Schwarz integral bound, and convergence ∫_0^U h e^{-z_ρ t} → ĥ(z_ρ) ≠ 0 are NOT yet formalized in Lean. |
| **A** | PTATG XI-XXXII | `PTATGEtaCausalVolterra:223` | `PTATG.EtaCausalVolterra.ssz_discrete_compression_law` | Exact identity ln((n+1)/n) = ln(1 + e^{-ln n}) and tight squeeze 1/(n+1) < ln(1+1/n) < 1/n proved unconditionally for ALL n ≥ 1. |
| **E** | PTATG XI-XXXII | `PTATGEtaCausalVolterra:277` | `PTATG.EtaCausalVolterra.ptatg_xi_xxxii_standalone_rh_remains_open` | Status ledger invariant (decide) asserting low_frequency_producer, unconditional_volterra_stability, and standalone_casu_casu_ptatg_rh remain openUnconditional. |
| **E** | PTATG XI-XXXII | `PTATGXiXxxiiConsolidated:14` | `PTATG.XiXxxiiConsolidated.consolidated_honesty_gate` | Consolidated honesty invariant (decide) binding PTATG XI-XXXII open status. |
| **A** | PTATG XXXIII | `PTATGDelayAndIntegrals:37` | `PTATG.DelayAndIntegrals.gArith_zero_of_neg` | Proves causal vanishing gArith w t = 0 for all t < 0 using Nat.floor_eq_zero and Real.exp_lt_one_iff. |
| **A** | PTATG XXXIII | `PTATGDelayAndIntegrals:46` | `PTATG.DelayAndIntegrals.eta_delay_conv_identity` | Unconditional pointwise reindexing theorem over ArithmeticFunction.moebius for ALL causal w : ℝ → ℝ and ALL t : ℝ via fiberwise divisorAntidiagonal bijection and eta_dirichlet_conv_div_n. |
| **A** | PTATG XXXIII | `PTATGDelayAndIntegrals:208` | `PTATG.DelayAndIntegrals.ptatg_xxxiii_exact_delay_equation` | Unconditional pointwise signed delay equation g(t) = w(t) - w(t - ln 2) + ∑_{n=2}^{⌊e^t⌋} ((-1)^n / n) g(t - ln n) for ALL causal w : ℝ → ℝ and ALL t : ℝ. |
| **A** | PTATG XXXIII | `PTATGDelayAndIntegrals:251` | `PTATG.DelayAndIntegrals.exp_tail_integral_exact` | Genuine Mathlib MeasureTheory.integral proof ∫ t in Set.Ioi U, exp(-β*t) = exp(-β*U)/β for all β > 0, U : ℝ. |
| **A** | PTATG XXXIII | `PTATGDelayAndIntegrals:260` | `PTATG.DelayAndIntegrals.exp_weight_interval_integral_exact` | Genuine Mathlib intervalIntegral FTC proof ∫ u in 0..U, exp(2*σ*u) = (exp(2*σ*U) - 1)/(2*σ) for all σ > 0. |
| **A** | PTATG XXXIII | `PTATGDelayAndIntegrals:280` | `PTATG.DelayAndIntegrals.integral_cauchy_schwarz_weighted` | Genuine Mathlib intervalIntegral weighted Cauchy-Schwarz inequality proved via nonnegative quadratic discriminant for any ContinuousOn g (Set.Icc 0 U). |
| **F** | PTATG XXXIII | `PTATGDelayAndIntegrals:361` | `PTATG.DelayAndIntegrals.ptatg_xxxii_integral_off_axis_lower_bound` | Genuine integral derivation of PTATG XXXII off-axis lower bound directly on J_σ(U) = ∫_0^U g(u)^2 exp(2(1-σ)u) du. Still conditional on the tail hypothesis h_abs/2 ≤ (∫_{Ioi U} e^{-βt})(∫_0^U |g|e^u); full Volterra integral k*g=h and ĥ(z_ρ) limit remain to be formalized. |
| **E** | PTATG XXXIII | `PTATGDelayAndIntegrals:423` | `PTATG.DelayAndIntegrals.ptatg_xxxiii_stability_and_rh_remain_open` | Honesty ledger invariant (decide) asserting unconditional_delay_stability_producer and standalone_casu_casu_ptatg_rh remain openUnconditional. |
| **A** | PTATG XXXIV-XXXVIII | `PTATGRenewalAndPair:15` | `PTATG.RenewalAndPair.ln2_div_ln3_irrational` | Unconditional irrationality proof ln 2 / ln 3 ∉ ℚ via Real.exp and unique parity of 2^q = 3^p (Nat.Prime.dvd_of_dvd_pow). |
| **A** | PTATG XXXIV-XXXVIII | `PTATGRenewalAndPair:47` | `PTATG.RenewalAndPair.majorant_dominates_signed` | Unconditional pointwise dominance |g(t)| ≤ G(t) for ALL causal delay solutions with minimum lag ln 2, proved by induction on t < k * ln 2. |
| **B** | PTATG XXXIV-XXXVIII | `PTATGRenewalAndPair:91` | `PTATG.RenewalAndPair.pair_diff_split_exact` | Exact algebraic split of consecutive signed terms (2m, 2m+1) into weight-difference and lag-difference terms (ring). |
| **A** | PTATG XXXIV-XXXVIII | `PTATGRenewalAndPair:102` | `PTATG.RenewalAndPair.pair_weight_diff_mvt_bound` | Genuine Mean Value Theorem proof (exists_hasDerivAt_eq_slope) yielding 0 ≤ (2m)^{-σ} - (2m+1)^{-σ} ≤ σ(2m)^{-σ-1} for all m ≥ 1, σ > 0. |
| **A** | PTATG XXXIV-XXXVIII | `PTATGRenewalAndPair:132` | `PTATG.RenewalAndPair.pair_delay_le_inv_two_m` | Exact logarithmic lag bound ln((2m+1)/(2m)) ≤ 1/(2m) for all m ≥ 1 via Real.log_le_sub_one_of_pos. |
| **A** | PTATG XXXIV-XXXVIII | `PTATGRenewalAndPair:143` | `PTATG.RenewalAndPair.pair_tail_sum_bound` | Unconditional finite telescoping bound ∑_{k<K} [(2(M+k))^{-σ} - (2(M+k)+1)^{-σ}] ≤ (2M)^{-σ} - (2(M+K))^{-σ} for ALL M ≥ 1, K : ℕ, σ > 0. |
| **B** | PTATG XXXIV-XXXVIII | `PTATGRenewalAndPair:160` | `PTATG.RenewalAndPair.renewal_mean_delay_term_pos` | Positivity of each renewal mean-delay summand (ln n) * n^{-(1+r)} > 0 for all n ≥ 2, r : ℝ. |
| **B** | PTATG XXXIV-XXXVIII | `PTATGContinuousPairAndBand:18` | `PTATG.ContinuousPairAndBand.evenKernel_bounds` | Unconditional pointwise bound 0 ≤ K_σ^{even}(u) ≤ e^{-σu} for ALL σ, u : ℝ. |
| **A** | PTATG XXXIV-XXXVIII | `PTATGContinuousPairAndBand:29` | `PTATG.ContinuousPairAndBand.continuous_pair_ftc_exact` | Genuine Mathlib intervalIntegral FTC proof ∫_{ln(2m)}^{ln(2m+1)} e^{-σu}(σf(t-u)+f'(t-u)) du = (2m)^{-σ}f(t-ln(2m)) - (2m+1)^{-σ}f(t-ln(2m+1)) for ALL C¹ f, t, σ : ℝ, m ≥ 1. |
| **A** | PTATG XXXIV-XXXVIII | `PTATGContinuousPairAndBand:74` | `PTATG.ContinuousPairAndBand.even_kernel_interval_integral_exact` | Genuine Mathlib intervalIntegral block evaluation ∫_{ln(2m)}^{ln(2m+1)} e^{-σu} du = ((2m)^{-σ} - (2m+1)^{-σ})/σ for all σ > 0, m ≥ 1. |
| **A** | PTATG XXXIV-XXXVIII | `PTATGContinuousPairAndBand:104` | `PTATG.ContinuousPairAndBand.low_band_contraction_threshold` | Exact unconditional low-band contraction q_σ(T) = (1-η)√(1+T²/σ²) < 1 for 0 ≤ T < T_crit(σ) = σ√(1/(1-η)² - 1). Applies on low band |ξ| < T_crit only (not uniform on ℝ). |
| **B** | PTATG XXXIV-XXXVIII | `PTATGBoundaryClosure:18` | `PTATG.BoundaryClosure.truncation_commutator_exact` | Exact algebraic commutator identity χ*f - P(χ*f) = χ*b + (χ*(Pf) - P(χ*f)) for any operator P and f - Pf = b. |
| **A** | PTATG XXXIV-XXXVIII | `PTATGBoundaryClosure:28` | `PTATG.BoundaryClosure.causal_boundary_support_zero` | General operator causality theorem: R_U(t) = 0 for all t ≤ U whenever P is causal and χ(s) = 1 for s ≤ U. |
| **A** | PTATG XXXIV-XXXVIII | `PTATGBoundaryClosure:42` | `PTATG.BoundaryClosure.boundary_exterior_kernel_bound` | Genuine Mathlib intervalIntegral Cauchy-Schwarz proof (∫_0^{U+1} e^{-σ(t-v)}|h(v)|dv)² ≤ (e^{-2σ(t-U-1)}/(2σ)) ∫_0^{U+1} h(v)² dv for any ContinuousOn h (Set.Icc 0 (U+1)). |
| **F** | PTATG XXXIV-XXXVIII | `PTATGBoundaryClosure:133` | `PTATG.BoundaryClosure.quantitative_boundary_instability_integral` | Genuine MeasureTheory.integral over Set.Ioi U proving 2(β-σ) b_abs² e^{2(β-σ)U} ≤ normSq_R. Conditional on tail Cauchy-Schwarz hypothesis hcs (no off-axis zero claimed). |
| **F** | PTATG XXXIV-XXXVIII | `PTATGBoundaryClosure:165` | `PTATG.BoundaryClosure.subexp_boundary_excludes_off_axis_zero` | Conditional contradiction excluding any β > σ from an exponential lower bound plus the unproved subexponential boundary producer ∀ δ > 0, R_U ≤ C e^{δU}. |
| **F** | PTATG XXXIV-XXXVIII | `PTATGBoundaryClosure:198` | `PTATG.BoundaryClosure.ptatg_xxxviii_final_rh_reduction` | Conditional final RH reduction: strip + symmetry (s ↦ 1-s) + unproved hno_right ⇒ Re ρ = 1/2. |
| **E** | PTATG XXXIV-XXXVIII | `PTATGBoundaryClosure:240` | `PTATG.BoundaryClosure.ptatg_i_xxxviii_standalone_rh_remains_open` | Honesty ledger invariant (decide) asserting unconditional_boundary_producer and standalone_casu_casu_ptatg_rh remain openUnconditional. |
| **E** | PTATG XXXIV-XXXVIII | `PTATGFinalClosureConsolidated:12` | `PTATG.FinalClosureRoot.ptatg_final_consolidated_honesty` | Consolidated PTATG I-XXXVIII honesty invariant (decide) binding openUnconditional status. |
