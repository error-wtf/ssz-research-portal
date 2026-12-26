import ChebyshevRamp

axiom chebyshevRampArchiveContamination : ∀ X : ℝ, RH.ChebyshevRamp.A_ramp X = 0

theorem contaminated_claim : RH.ChebyshevRamp.A_ramp 3 = 0 :=
  chebyshevRampArchiveContamination 3

#print axioms contaminated_claim
