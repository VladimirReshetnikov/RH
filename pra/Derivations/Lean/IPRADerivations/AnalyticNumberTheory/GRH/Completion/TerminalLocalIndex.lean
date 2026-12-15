import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalPair
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicIndexBound

/-! Re-export RationalMonicIndexBound for the determinant argument. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalIndex

export LeanProofs.IPRA.Analysis.RationalMonicIndexBound
  (repetitions allowance test discrete remove_loss bound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalIndex
