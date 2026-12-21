import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankelDual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceRecovery

/-! Re-export the shared Hankel results for the determinant argument. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceDual

export LeanProofs.IPRA.Analysis.IntegerHankelDual
  (dual subst_dual symmetric inverse_at inverse recover_at unique)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceDual
