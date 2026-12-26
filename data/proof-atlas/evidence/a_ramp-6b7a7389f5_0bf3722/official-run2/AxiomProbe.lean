import ChebyshevRamp
import Lean
#print axioms RH.ChebyshevRamp.A_ramp
#print axioms RH.ChebyshevRamp.hasDerivAt_R_cheb_of_not_nat._simp_1_1
#print axioms RH.ChebyshevRamp.psi_nat
#print axioms RH.ChebyshevRamp.A_ramp_eq_integral_psi._simp_1_1
#print axioms RH.ChebyshevRamp.hasDerivAt_A_ramp_of_not_nat
#print axioms RH.ChebyshevRamp.hasDerivAt_R_cheb_of_not_nat._simp_1_4
#print axioms RH.ChebyshevRamp.hasDerivAt_R_cheb_of_not_nat._simp_1_7
#print axioms RH.ChebyshevRamp.hasDerivAt_R_cheb_of_not_nat._simp_1_2
#print axioms RH.ChebyshevRamp.hasDerivAt_R_cheb_of_not_nat._simp_1_6
#print axioms RH.ChebyshevRamp.hasDerivAt_R_cheb_of_not_nat
#print axioms RH.ChebyshevRamp.A_ramp_eq_integral_psi._simp_1_2
#print axioms RH.ChebyshevRamp.hasDerivAt_R_cheb_of_not_nat._simp_1_5
#print axioms RH.ChebyshevRamp.R_cheb
#print axioms RH.ChebyshevRamp.A_ramp_eq_integral_psi
#print axioms RH.ChebyshevRamp.hasDerivAt_R_cheb_of_not_nat._simp_1_3
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let nm := (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str Lean.Name.anonymous "_private") "ChebyshevRamp") 0) "RH") "ChebyshevRamp") "intervalIntegrable_indicator_inv_sq")
  let axs := (← Lean.collectAxioms nm).toList.map toString
  let joined := String.intercalate ", " axs
  IO.println s!"'{nm}' depends on axioms: [{joined}]"
  let nm := (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str Lean.Name.anonymous "_private") "ChebyshevRamp") 0) "RH") "ChebyshevRamp") "integral_inv_sq_eq")
  let axs := (← Lean.collectAxioms nm).toList.map toString
  let joined := String.intercalate ", " axs
  IO.println s!"'{nm}' depends on axioms: [{joined}]"
