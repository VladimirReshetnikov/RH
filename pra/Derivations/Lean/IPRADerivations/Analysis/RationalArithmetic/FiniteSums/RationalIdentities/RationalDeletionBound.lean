import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFractionSumBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalListDeletion
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # A lower bound after deleting a reindexed rational list

If each reindexed loss is at most c times the corresponding original
term, the retained sum is at least (1 − c) times the original sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open RationalAlgebra (add_congr multiply_add multiply_commutative multiply_negative negative_antitone)
open RationalArgmin (rationalEq rationalLE rationalLE_congr subst_rationalLE eq_le)
open RationalArithmetic (add multiply subst_multiply)
open RationalDivision (subtract multiply_rationalEq_congr rationalEq_refl rationalEq_symm
  rationalEq_multiply_one_right)
open RationalGaussianEmbedding (scalarOne)
open RationalOrderLaws (rationalLE_add_nonneg rationalLE_of_rationalEq_right)

theorem deletion_bound {M : PRAModel} {x : M.V} {F G R A : PTm 2} {s t c N y : PTm 1}
    (before : rationalEq s (sum F N y) ∈ theory M x)
    (after : rationalEq t (sum G N y) ∈ theory M x)
    (split : ∀ i, lt i N ∈ theory M x →
      rationalEq (inst2 F i y) (add (inst2 G i y) (inst2 R i y)) ∈ theory M x)
    (matchSum : (sum A N y ≐ sum R N y) ∈ theory M x)
    (bound : ∀ i, lt i N ∈ theory M x →
      rationalLE (inst2 A i y) (multiply c (inst2 F i y)) ∈ theory M x) :
    rationalLE (multiply (subtract scalarOne c) s) t ∈ theory M x := by
  have rows : Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (inst2 A (var 0) (Syn.shift y))
        (multiply (Syn.shift c) (inst2 F (var 0) (Syn.shift y)))) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ N).mpr ?_
    · exact trivial
    simpa only [subst_rationalLE,subst_multiply,subst_inst2,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift] using bound
  ipra_derive [before,rows,retained := deletion before after split matchSum]
  have loss := rationalLE_congr (.eqRefl _)
    ((multiply_rationalEq_congr (rationalEq_refl c) (rationalEq_symm before)).eqTrans
      (multiply_commutative c s)) (sum_le_scaled A F N y y c rows)
  refine rationalLE_of_rationalEq_right (rationalEq_symm retained) ?_
  exact rationalLE_congr ((add_congr (.eqRefl _) (multiply_negative s c).eqSymm).eqTrans
    ((multiply_add s scalarOne _).eqSymm.eqTrans (multiply_commutative _ _))) (.eqRefl _)
    (rationalLE_add_nonneg (eq_le (rationalEq_multiply_one_right s)) (negative_antitone _ _ loss))

#print axioms deletion_bound

end LeanProofs.IPRA.Analysis.RationalFiniteSum
