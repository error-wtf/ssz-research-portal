import Mathlib

/-- Intentional isolated audit control; never imported by target evidence. -/
axiom laguerreBoundaryArchiveContamination : (1 : ℝ) = 0

theorem laguerreBoundaryContaminated : (1 : ℝ) = 0 :=
  laguerreBoundaryArchiveContamination

#print axioms laguerreBoundaryContaminated
