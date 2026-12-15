import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalConstant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalStandard
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConvolutionPlace
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicIteration

/-! Re-export RationalMonicIteration for the determinant argument. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalRemainder

export LeanProofs.IPRA.Analysis.RationalMonicIteration
  (iterate subst_iterate start advance shape invariant subst_invariant valuations
   sound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalRemainder
