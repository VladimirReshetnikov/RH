import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalEulerStrip
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction
import IPRADerivations.Foundations.GeneratedModels.WeightedSelection

/-! # Iterating complementary Euler factors

The all-selected weight compensates for each factor removed from
the current scalar. The resulting upper bound includes the empty list. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalFiniteProduct

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_induction)
open ModelCompleteness (PRAModel)
open WeightedSelection (base factor weight denominator)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalLE rationalLE_congr subst_rationalLE transitive eq_le)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (subtract rationalEq_symm rationalEq_trans rationalEq_refl
  rationalEq_multiply_congr rationalEq_multiply_one_left rationalEq_multiply_one_right)
open RationalGaussianEmbedding (scalarOne)
open RationalNonnegativePowers (fraction_congr)

private theorem weight_succ {Γ : List (Fm PTm 1)} (g : PTm 2) (i y : PTm 1) :
    Γ ⊢[PRAAx] weight g zero (succ i) y ≐ weight g zero i y * succ (succ (inst2 g i y)) := by
  refine (prod_succ' (factor g zero) i y).eqTrans (congrMul (.eqRefl _) ?_)
  simp only [factor,base,inst2,PTm.subst_add,PTm.subst_succ,subst_eqb,PTm.subst_zero]
  exact (congrAdd (.eqRefl _) (eqb_of_eq (.eqRefl zero))).eqTrans (succ_eq_add_one _).eqSymm

theorem weighted_strip {M : PRAModel} {x : M.V} (S g : PTm 2) (N y : PTm 1)
    (steps : ∀ i, lt i N ∈ theory M x →
      rationalLE (multiply (subtract scalarOne (fraction one (succ (succ (inst2 g i y)))))
        (inst2 S i y)) (inst2 S (succ i) y) ∈ theory M x)
    (last : rationalEq (inst2 S N y) scalarOne ∈ theory M x) :
    rationalLE (inst2 S zero y) (fraction (weight g zero N y) (denominator g N y)) ∈ theory M x := by
  let φ := rationalLE (Syn.shift (inst2 S zero y))
    (multiply (fraction (ap2 (prodF (factor g zero)) (var 0) (Syn.shift y))
      (ap2 (prodF (base g)) (var 0) (Syn.shift y))) (inst2 S (var 0) (Syn.shift y)))
  let P := fun i => rationalLE (inst2 S zero y)
    (multiply (fraction (weight g zero i y) (denominator g i y)) (inst2 S i y)) ∈ theory M x
  suffices h : P N by
    unfold P at h
    ipra_derive [h,last]
    exact transitive h (eq_le (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) last)
      (rationalEq_multiply_one_right _)))
  refine bounded_induction (P := P) (M := M) (x := x) (φ := φ) N (.qf trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,P,weight,denominator,subst_rationalLE,subst_multiply,subst_fraction,subst_ap2,
      subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · unfold P
    ipra_derive []
    exact rationalLE_congr (.eqRefl _) (multiply_congr
      (fraction_congr (prod_zero (factor g zero) y) (prod_zero (base g) y)).eqSymm (.eqRefl _))
      (eq_le (rationalEq_symm (rationalEq_multiply_one_left _)))
  · intro i hi ih
    unfold P at ih ⊢
    ipra_derive [ih,step := steps i hi,hD := WeightedSelection.positive (D := M) (x := x) g i y]
    exact transitive ih (rationalLE_congr (.eqRefl _) (multiply_congr
      (fraction_congr (weight_succ g i y) (prod_succ' (base g) i y)).eqSymm (.eqRefl _))
      (strip_step (weight g zero i y) hD (Common.one_le_succ (inst2 g i y))
        ((succ_eq_add_one _).eqTrans (add_comm _ _)) step))

#print axioms weighted_strip

end LeanProofs.IPRA.Analysis.RationalFiniteProduct
