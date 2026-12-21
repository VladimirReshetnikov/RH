import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartRecurrence

/-! An extension of the original 2m traces has exactly the same
Hankel matrix, right hand side and recovered coefficient codes. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

export LeanProofs.IPRA.Analysis.IntegerHankel
  (extendsTrace subst_extendsTrace extend_at same_hankel same_tail)
export LeanProofs.IPRA.Analysis.IntegerHankelRecovery (same_modulus)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
