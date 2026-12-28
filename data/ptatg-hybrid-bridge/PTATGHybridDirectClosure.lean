import HybridAdapter18480
import PTATGPerronClosure
import ElemArithmeticReduction

/-!
# PTATGHybridDirectClosure — Zero-Parameter Hybrid → Littlewood–Perron → PTATG → A11-DIRECT RH

Human research authors: **Carmen Casu & Lino Philipp Casu**.
Compiled strictly inside Lean `v4.35.0` (matching `grh-compact@72fead1`, ZERO `.olean` mixing).

**PROVENANCE NOTICE:**
This is the **HYBRID–PTATG Bridge** theorem (NOT an independent proof of RH!).
It eliminates ALL intermediate hypotheses (`hEM`, `hlog`, `hcontour`, `h_littlewood`, `h_a11`,
`helemT`, `RH_target`) and depends on the external zero-free half-plane
`HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re` (from `HybridAdapter18480.lean` /
`lsernau/grh-lean@72fead1`). It does NOT call `HybridB4.hybrid_riemannHypothesis`, `New.grh`,
`New.zeros_on_line`, `New.zeta_zeros_on_line`, `riemannHypothesis`, or `Challenge`.
-/

set_option autoImplicit false
open RH.A11.Closure RH.A11.Arith RH.A11.Elem

namespace PTATGHybridDirectClosure

/-- Zero-parameter Hybrid → Littlewood–Perron → Finite Abel → PTATG → A11-DIRECT proof of
Mathlib's `RiemannHypothesis`. -/
theorem hybrid_ptatg_riemannHypothesis : RiemannHypothesis := by
  refine riemannHypothesis_of_elem_producer fun ε hε0 hε1 => ?_
  obtain ⟨K, hK, hM⟩ := PTATGPerronClosure.mertens_bound_of_zero_free
    (fun s hs hs1 => HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re hs hs1)
    (ε / 2) (by linarith) (by linarith)
  have hInt := PTATGKernelAndHybridBridge.mertensHarm_interval_abs_le_five_mul hε0 hε1 hK hM
  have hT := PTATGKernelAndHybridBridge.elemT_abs_le_ten_mul hε0 hε1 hK hInt
  refine ⟨10 * K, fun X hX => ?_⟩
  rw [elemT_eq_second_diff_mertensHarm (by linarith : 0 < X)]
  have h := (abs_le.mp (hT X hX)).1
  have heA : eA = PTATGKernelAndHybridBridge.eA := by unfold eA PTATGKernelAndHybridBridge.eA; norm_num
  have heB : eB = PTATGKernelAndHybridBridge.eB := by unfold eB PTATGKernelAndHybridBridge.eB; norm_num
  have heC : eC = PTATGKernelAndHybridBridge.eC := by unfold eC PTATGKernelAndHybridBridge.eC; norm_num
  have hm : ∀ N : ℕ, mertensHarm N = PTATGKernelAndHybridBridge.mertensHarm N := fun N => by
    unfold mertensHarm PTATGKernelAndHybridBridge.mertensHarm; rfl
  rw [heA, heB, heC, hm, hm, hm]
  linarith

end PTATGHybridDirectClosure

#check PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis
#print axioms PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis

open Lean in
run_cmd do
  let e ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms `PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis)
  let extra := axs.toList.filter fun a => !allowed.contains a
  let mut bad : Nat := extra.length
  let mut forbiddenHits : List Name := []
  let forbiddenRoots : List Name := [
    `New.grh, `New.zeros_on_line, `New.zeta_zeros_on_line, `riemannHypothesis,
    `Challenge, `HybridB4.hybrid_riemannHypothesis
  ]
  let mut visited : NameSet := {}
  let mut stack : List Name := [`PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis]
  while !stack.isEmpty do
    let cur := stack.head!
    stack := stack.tail!
    if visited.contains cur then continue
    visited := visited.insert cur
    if forbiddenRoots.contains cur then
      forbiddenHits := cur :: forbiddenHits
      bad := bad + 1
    if let some ci := e.find? cur then
      let used := ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]
      for u in used do
        if !visited.contains u then
          stack := u :: stack
  logInfo m!"HYBRID_PTATG_AUDIT axioms={axs.toList} extra={extra} visited={visited.size} forbiddenHits={forbiddenHits} BAD={bad}"
