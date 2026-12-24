import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Deleting a reindexed list from a rational sum

Each original term splits into a retained term and a removed term.
The removed list can be replaced by any list with the same total. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open RationalAlgebra (add_associative add_congr)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalArithmetic (add)
open RationalDivision (subtract subtract_self rationalEq_add_zero_right rationalEq_of_eq
  rationalEq_subtract_congr rationalEq_symm rationalEq_trans)
open RationalSumAdditivity (addedBody added_term sum_additive)

theorem deletion {M : PRAModel} {x : M.V} {F G R A : PTm 2} {s t N y : PTm 1}
    (before : rationalEq s (sum F N y) ∈ theory M x)
    (after : rationalEq t (sum G N y) ∈ theory M x)
    (split : ∀ i, lt i N ∈ theory M x →
      rationalEq (inst2 F i y) (add (inst2 G i y) (inst2 R i y)) ∈ theory M x)
    (matchSum : (sum A N y ≐ sum R N y) ∈ theory M x) :
    rationalEq t (subtract s (sum A N y)) ∈ theory M x := by
  have parts : termwiseEq F (addedBody G R) N y (pairT y y) ∈ theory M x := by
    unfold termwiseEq
    refine (bounded_iff M x _ ?_ N).mpr ?_
    · exact trivial
    intro i hi
    simp only [subst_rationalEq,subst_term,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    exact ipra_fact [h := split i hi] =>
      rationalEq_congr (.eqRefl _) (added_term G R i y y).eqSymm h
  ipra_derive [before,after,parts,matchSum]
  have total := (sum_ext F (addedBody G R) N y (pairT y y) parts).eqTrans (sum_additive G R N y y)
  have diff := rationalEq_subtract_congr (rationalEq_trans before (rationalEq_of_eq total))
    (rationalEq_of_eq matchSum)
  refine rationalEq_trans after (rationalEq_symm (rationalEq_trans diff ?_))
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_add_zero_right _)
  exact (add_associative _ _ _).eqTrans (add_congr (.eqRefl _) (subtract_self _))

#print axioms deletion

end LeanProofs.IPRA.Analysis.RationalFiniteSum
