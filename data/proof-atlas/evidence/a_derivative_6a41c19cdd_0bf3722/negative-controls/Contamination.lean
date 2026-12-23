import Mathlib

/-- Intentional isolated audit control; never imported by target evidence. -/
axiom aDerivativeArchiveContamination : (1 : ℝ) = 0

theorem aDerivativeContaminated : (1 : ℝ) = 0 :=
  aDerivativeArchiveContamination

#print axioms aDerivativeContaminated
