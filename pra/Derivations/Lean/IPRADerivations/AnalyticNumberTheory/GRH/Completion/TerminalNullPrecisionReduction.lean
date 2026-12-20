import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.Representatives
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionSum

/-! Re-export the choice of representatives used in the replay of an expansion. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

export LeanProofs.IPRA.Analysis.GradedExponential
  (representatives subst_representatives representative_at representative_residues
   reselect subst_reselect reselect_at reselect_match)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
