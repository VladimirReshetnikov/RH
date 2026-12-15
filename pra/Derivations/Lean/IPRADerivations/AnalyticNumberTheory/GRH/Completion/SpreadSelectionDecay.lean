import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GeometricSequenceDecay

/-!
# Geometric decay of the codimension along a selected family

Compatibility re-export wrapper of
`IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GeometricSequenceDecay`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionDecay

export LeanProofs.IPRA.Analysis.GeometricSequenceDecay
  (invariant invariant_QF subst_invariant invariant_zero decay_step
   rankSequence spreadGain geometric_decay reached_of_invariant
   rank_fraction_of_spread rank_le_of_sequence one_le_right_factor one_le_rank)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionDecay
