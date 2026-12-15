import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialScalar

/-! # Arithmetic used by the local exponential jets

The scale equations and the exact valuation of each scalar are
independent of the jet construction. Re-export the shared results
under the names used in the coefficient and coupling proofs. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

export LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales
  (scales subst_scales inertDegree ramifiedDegree subst_inertDegree subst_ramifiedDegree
   inert_square inert ramified rootExponent factorialCost whole residue subst_rootExponent
   subst_factorialCost subst_whole subst_residue digit_surplus covers scaled_divisibility
   whole_covers whole_divisibility)

export LeanProofs.IPRA.Analysis.ExponentialScalar
  (divisor scalar subst_divisor subst_scalar divisor_positive divisor_value scalar_value
   scalar_integral numerator_value scalar_surplus)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
