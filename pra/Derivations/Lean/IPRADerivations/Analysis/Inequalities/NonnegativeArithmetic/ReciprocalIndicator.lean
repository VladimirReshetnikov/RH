import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ReciprocalTable
import IPRADerivations.Core.SumOrder

/-! # Selecting reciprocals by an arithmetic label

A mask may use any rational code for each selected value or zero.
The sum is the canonical sum with a zero or one numerator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_neg_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction fraction_order subst_fraction)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalFiniteSum (sum term sum_ext subst_term termwiseEq)
open RationalMask (pick)
open RationalNonnegativePowers (fraction_congr)

def indicator (f : PTm 2) (b : PTm 1) : PTm 2 := eqb f (inst1 b (var 1))

theorem indicator_at (f : PTm 2) (b i : PTm 1) :
    inst2 (indicator f b) i (var 0) = eqb (inst2 f i (var 0)) b := by
  simp only [indicator,inst2,subst_eqb,subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

theorem indicator_sum_le {Γ : List (Fm PTm 1)} (f : PTm 2) (b k : PTm 1) :
    Γ ⊢[PRAAx] le (ap2 (sumF (indicator f b)) k (var 0)) k := by
  refine le_congr (.eqRefl _) ((sum_const_param k one).eqTrans (Common.mul_one_right _))
    (sum_le_params _ _ _ _ _ ?_)
  ipra_enter [_hi]
  simp only [indicator,inst2,subst_eqb,Syn.subst_var,Matrix.cons_val_one]
  exact Common.eqb_le_one _ _

variable {M : PRAModel} {x : M.V} {u F f : PTm 2} {K b : PTm 1}

theorem sum_indicator
    (size : ∀ i, lt i K ∈ theory M x → le one (inst2 u i (var 0)) ∈ theory M x)
    (rows : ∀ i, lt i K ∈ theory M x → pick M x ((inst2 f i (var 0) ≐ b) ∈ theory M x)
      (inst2 F i (var 0)) (inst2 (ordinary u) i (var 0))) :
    (sum F K (var 0) ≐ sum (fraction (indicator f b) u) K (var 0)) ∈ theory M x := by
  have all : termwiseEq F (fraction (indicator f b) u) K (var 0) (var 0) ∈ theory M x := by
    unfold termwiseEq
    refine (bounded_iff M x _ ?_ K).mpr ?_
    · exact trivial
    intro i hi
    simp only [subst_rationalEq,subst_term,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    have read : term (fraction (indicator f b) u) i (var 0) =
        fraction (eqb (inst2 f i (var 0)) b) (inst2 u i (var 0)) := by
      rw [term,inst2,subst_fraction,← indicator_at f b i]
      rfl
    rw [read]
    by_cases hit : (inst2 f i (var 0) ≐ b) ∈ theory M x
    · have yes := (rows i hi).1 hit
      rw [ordinary_at] at yes
      ipra_derive [hit,yes]
      exact rationalEq_trans yes (rationalEq_of_eq (fraction_congr (eqb_of_eq hit).eqSymm (.eqRefl _)))
    · ipra_derive [pos := size i hi,no := (rows i hi).2 hit,miss := mem_neg_iff.mpr hit]
      refine rationalEq_trans no (rationalEq_trans ?_
        (rationalEq_of_eq (fraction_congr (eqb_of_ne miss).eqSymm (.eqRefl _))))
      exact RationalArgmin.antisymm
        (fraction_order zero one zero _ (le_refl _) pos (le_congr (mul_zero _).eqSymm (zero_mul _).eqSymm (le_refl _)))
        (fraction_order zero _ zero one pos (le_refl _) (le_congr (mul_zero _).eqSymm (zero_mul _).eqSymm (le_refl _)))
  exact ipra_fact [all] => sum_ext _ _ _ _ _ all

#print axioms indicator_at
#print axioms indicator_sum_le
#print axioms sum_indicator

end LeanProofs.IPRA.Analysis.BinaryDamping
