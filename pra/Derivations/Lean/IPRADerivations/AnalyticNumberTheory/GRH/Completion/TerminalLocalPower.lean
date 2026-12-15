import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDeterminantIteration

/-! Re-export RationalDeterminantIteration for the determinant argument. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPower

export LeanProofs.IPRA.Analysis.RationalDeterminantIteration
  (iterate subst_iterate start advance invariant subst_invariant valuations test
   sound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPower
