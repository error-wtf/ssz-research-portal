import Lean
import PhaseRelations
import AlternatingMode
import PhaseBinding
import DiscretePhaseResonance
import SSZPotential
import SSZVariationalLogic
import SSZAnalyticTargets
import AxiomControl

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let moduleNames : List Name := [`PhaseRelations, `AlternatingMode, `PhaseBinding, `DiscretePhaseResonance, `SSZPotential, `SSZVariationalLogic, `SSZAnalyticTargets, `AxiomControl]
  let mut total : Nat := 0
  for moduleName in moduleNames do
    let some idx := env.getModuleIdx? moduleName | throwError "audited module missing: {moduleName}"
    let mut count : Nat := 0
    for (n, ci) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        let kind := match ci with
        | .axiomInfo _ => "axiom"
        | .defnInfo _ => "def"
        | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        let ty ← liftTermElabM (Meta.ppExpr ci.type)
        let valueText ← match ci.value? true with
          | some expr => do
            let text ← liftTermElabM (Meta.ppExpr expr)
            pure (toString text)
          | none => pure ""
        let axioms ← Lean.collectAxioms n
        let row := Json.mkObj [
          ("module", toJson (toString moduleName)),
          ("name", toJson (toString n)),
          ("kind", toJson kind),
          ("type", toJson (toString ty)),
          ("value", toJson valueText),
          ("axioms", toJson (axioms.map toString)),
          ("levelParams", toJson (ci.levelParams.map toString)),
          ("isUnsafe", toJson ci.isUnsafe),
          ("isPartial", toJson ci.isPartial)
        ]
        logInfo m!"LEAN_INVENTORY_ROW {row.compress}"
        count := count + 1
        total := total + 1
    logInfo m!"LEAN_INVENTORY_MODULE_END {moduleName} {count}"
  logInfo m!"LEAN_INVENTORY_END {total}"
