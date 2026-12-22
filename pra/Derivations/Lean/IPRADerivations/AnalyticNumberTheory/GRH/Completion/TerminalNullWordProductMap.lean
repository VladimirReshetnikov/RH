import IPRADerivations.Foundations.SequenceBlockMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAll

/-! Apply a coefficient function to every occurrence in a list of prime power blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

export LeanProofs.IPRA.Foundations.SequenceEvaluation (applyEntry)
export LeanProofs.IPRA.Foundations.SequenceBlockMap
  (occurrence subst_occurrence applied mapBlocks subst_mapBlocks map_row map_occurrence)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
