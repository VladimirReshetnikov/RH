import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialCharge
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ValuationFloor

/-! Shared graded exponential bounds used by the jet estimates. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

export LeanProofs.IPRA.Analysis.GradedExponential
  (shiftPrice subst_shiftPrice clearedEstimate subst_clearedEstimate recover_price selectorTariff
   subst_selectorTariff selector_floor selector_strict_floor selector_product_floor)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
