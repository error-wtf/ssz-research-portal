import Mathlib
/-!
# SSZ V46 — Nonlinear Hyperbolicity Domain & Exact Dynamic Causality Obstruction for V39
Human research originators: Carmen Casu & Lino Casu.
Formalizes both the positive spatial principal-symbol region (`6d² < 1 + 2b²`)
and the exact threshold (`0 < d < 4b`) where the parallel V39 characteristic root
`u_+` strictly exceeds the speed of light `1` — rigorously proving that static V39
causality does NOT persist on generic dynamic backgrounds.
-/
namespace SSZ.V46

def K_dyn (b : ℝ) : ℝ := 1 + 6 * b ^ 2
def M_par (b d : ℝ) : ℝ := 12 * b * d
def H_par (b d : ℝ) : ℝ := 1 + 6 * b ^ 2 - 6 * d ^ 2
def H_perp (b d : ℝ) : ℝ := 1 + 2 * b ^ 2 - 6 * d ^ 2

/-- Spatial principal matrix is strictly positive definite iff `6d² < 1 + 2b²`. -/
theorem spatial_pos_def_iff (b d : ℝ) :
    (0 < H_par b d ∧ 0 < H_perp b d) ↔ 6 * d ^ 2 < 1 + 2 * b ^ 2 := by
  unfold H_par H_perp
  constructor
  · rintro ⟨_, hp⟩; linarith
  · intro h; exact ⟨by nlinarith, by linarith⟩

/-- Parallel characteristic polynomial `P(u) = K u² - 2 M u - H`. -/
def P_char (b d u : ℝ) : ℝ :=
  K_dyn b * u ^ 2 - 2 * M_par b d * u - H_par b d

/-- Exact evaluation at the light cone `u = 1`: `P(1) = 6d(d - 4b)`. -/
theorem char_at_lightcone (b d : ℝ) :
    P_char b d 1 = 6 * d * (d - 4 * b) := by
  unfold P_char K_dyn M_par H_par; ring

/-- Exact dynamic causality obstruction for V39: whenever `0 < d < 4b` inside the
hyperbolic regime, the forward parallel characteristic root `u_+` satisfies `u_+ > 1`. -/
theorem v39_dynamic_superluminal_root {b d : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hlt : d < 4 * b) (hhyp : 6 * d ^ 2 < 1 + 2 * b ^ 2) :
    let K := K_dyn b
    let M := M_par b d
    let H := H_par b d
    1 < (M + Real.sqrt (M ^ 2 + K * H)) / K := by
  intro K M H
  have hK : 0 < K := by dsimp [K, K_dyn]; positivity
  have hH : 0 < H := by dsimp [H, H_par]; nlinarith
  have hdisc : 0 ≤ M ^ 2 + K * H := by positivity
  rw [one_lt_div hK]
  have h1 : K - M < Real.sqrt (M ^ 2 + K * H) := by
    by_cases hsign : K - M ≤ 0
    · exact lt_of_le_of_lt hsign (Real.sqrt_pos.mpr (by positivity))
    · push Not at hsign
      rw [Real.lt_sqrt hsign.le]
      have hP1 : P_char b d 1 < 0 := by
        rw [char_at_lightcone]; nlinarith
      dsimp [P_char, K, M, H] at hP1 ⊢
      nlinarith
  linarith

end SSZ.V46
