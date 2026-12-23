import Mathlib

/-- Intentional isolated audit control; never imported by target evidence. -/
axiom aSecondArchiveContamination : (1 : ℝ) = 0

theorem aSecondContaminated : (1 : ℝ) = 0 :=
  aSecondArchiveContamination

#print axioms aSecondContaminated
