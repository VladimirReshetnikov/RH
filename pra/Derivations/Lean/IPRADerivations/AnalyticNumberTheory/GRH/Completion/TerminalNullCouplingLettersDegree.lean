import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeWord

/-! Pack a power of one variable followed by a single variable. The two
letters may coincide since the total degree fits one digit. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

export LeanProofs.IPRA.Foundations.KroneckerDegrees
  (letterIndex subst_letterIndex letter_power_degree letter_degree)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
