import E067B2A3Radial

namespace RadialA4Controls

/-- Construction check at f=h=φ=1: F=1, q=1, hence a4=1/2. -/
theorem construction_unit :
    E067B2A3Radial.a4 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 0 = 1 / 2 := by
  norm_num [E067B2A3Radial.a4, E067B2A3Radial.F, E067B2A3Radial.q]

/-- Construction check with φ=3: F=-1, q=1, hence a4=-1/2. -/
theorem construction_negative_F :
    E067B2A3Radial.a4 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (3 : ℝ)) 0 = -1 / 2 := by
  norm_num [E067B2A3Radial.a4, E067B2A3Radial.F, E067B2A3Radial.q]

/-- Construction check with zero product: q=0, hence a4=0. -/
theorem construction_zero_product :
    E067B2A3Radial.a4 (fun _ => (0 : ℝ)) (fun _ => (5 : ℝ)) (fun _ => (0 : ℝ)) 0 = 0 := by
  norm_num [E067B2A3Radial.a4, E067B2A3Radial.F, E067B2A3Radial.q]

/-- Lean's Real.sqrt is total: a negative radicand is mapped to zero. -/
theorem construction_negative_radicand_totalized :
    E067B2A3Radial.a4 (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) 0 = 0 := by
  have hs : Real.sqrt (-1 : ℝ) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (by norm_num)
  norm_num [E067B2A3Radial.a4, E067B2A3Radial.F, E067B2A3Radial.q, hs]

/-- Altered-statement check: omitting the final division by two changes the value. -/
theorem altered_without_div_two_distinct :
    E067B2A3Radial.a4 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 0 ≠
      E067B2A3Radial.F (fun _ => (1 : ℝ)) 0 * E067B2A3Radial.q (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 0 := by
  norm_num [E067B2A3Radial.a4, E067B2A3Radial.F, E067B2A3Radial.q]

end RadialA4Controls
