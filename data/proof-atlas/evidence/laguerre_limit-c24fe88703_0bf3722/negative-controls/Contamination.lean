import Mathlib

/-- Intentional isolated audit control; never imported by target evidence. -/
axiom laguerreLimitArchiveContamination : (1 : ℝ) = 0

theorem laguerreLimitContaminated : (1 : ℝ) = 0 :=
  laguerreLimitArchiveContamination

#print axioms laguerreLimitContaminated
