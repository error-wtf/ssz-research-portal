import Mathlib

/-- Intentional isolated audit control; never imported by target evidence. -/
axiom pDerivativeArchiveContamination : (1 : ℝ) = 0

theorem pDerivativeContaminated : (1 : ℝ) = 0 :=
  pDerivativeArchiveContamination

#print axioms pDerivativeContaminated
