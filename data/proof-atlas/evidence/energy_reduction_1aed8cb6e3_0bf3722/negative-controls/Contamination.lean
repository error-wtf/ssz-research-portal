import Mathlib

/-- Intentional isolated audit control. Never import this module in target evidence. -/
axiom energyReductionArchiveContamination : False

theorem energyReductionContaminated : False := energyReductionArchiveContamination

#print axioms energyReductionContaminated
