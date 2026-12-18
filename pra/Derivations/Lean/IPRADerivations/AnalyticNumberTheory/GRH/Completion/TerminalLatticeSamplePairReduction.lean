import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalReducedComposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairComposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleEvaluation

/-! Use the shared polynomial operations in the sample calculation. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis

export RationalReducedComposition
  (coeffs subst_coeffs strip subst_strip strip_at strip_coeffs reduce subst_reduce reduce_coeffs)

abbrev partner {n : ℕ} (F C P m : PTm n) := RationalReducedComposition.composeMod F C P m
ipra_subst partner [RationalReducedComposition.subst_composeMod]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
