import IPRADerivations.Analysis.Polynomials.Horner.RationalPolynomialComposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPolynomial

/-! Use the shared polynomial operations in the sample calculation. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

export LeanProofs.IPRA.Analysis.RationalPolynomialComposition
  (step compose subst_step subst_compose compose_zero compose_succ reads subst_reads initial
   advance substitution)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
