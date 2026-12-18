import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductValues
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalEqualPowers
import IPRADerivations.Analysis.RationalArithmetic.ProportionalProducts

/-! # Multiplying pointwise quotients with different parameter codes

Only the denominator list has to be regular for the product identity.
If both lists are regular then so is the list of quotients. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDividedPowers (shuffle one_squared)
open RationalDivision (divide subst_divide divide_multiply_right divide_rationalEq_congr
  divide_of_product multiply_one_right multiply_divide_cancel multiply_rationalEq_congr
  rationalEq_of_eq rationalEq_recode rationalEq_refl rationalEq_trans rationalEq_symm)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuationOrder (nonzero_of_rationalEq value_divide value_one)
open RationalScalarDeterminantGaussianEmbedding (product subst_product product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g t : PTm 2} {m x y z i : PTm n}

def pointwiseQuotient (f g t : PTm 2) (m x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    inst2 t (var 0) (Syn.shift z) ≐
      divide (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))

ipra_subst pointwiseQuotient [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_divide]

theorem quotient_at (h : Γ ⊢[PRAAx] pointwiseQuotient f g t m x y z)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] inst2 t i z ≐ divide (inst2 f i x) (inst2 g i y) := by
  ipra_elim h at i with [hi] using [pointwiseQuotient,subst_inst2,subst_divide]

theorem quotient_regular (h : Γ ⊢[PRAAx] pointwiseQuotient f g t m x y z)
    (a : Γ ⊢[PRAAx] regular f m x) (b : Γ ⊢[PRAAx] regular g m y) :
    Γ ⊢[PRAAx] regular t m z := by
  unfold regular
  ipra_enter [hi]
  exact nonzero_of_rationalEq
    (value_divide two _ _ prime_two (a.allOpen.wk.impE hi) (b.allOpen.wk.impE hi)).andE₁
    (rationalEq_of_eq (h.allOpen.wk.impE hi))

theorem product_of_quotients (h : Γ ⊢[PRAAx] pointwiseQuotient f g t m x y z)
    (b : Γ ⊢[PRAAx] regular g m y) :
    Γ ⊢[PRAAx] rationalEq (product f m x) (multiply (product t m z) (product g m y)) := by
  ipra_induct_upto m (trivial) using [subst_rationalEq,subst_product,subst_multiply]
  · ipra_rw [product_zero,product_zero,product_zero] using [subst_rationalEq,subst_multiply]
    exact rationalEq_of_eq one_squared.eqSymm
  · ipra_step [ih,hi] with [h,b] using
      [subst_rationalEq,subst_product,subst_multiply,subst_pointwiseQuotient,subst_regular]
    have e := quotient_at h hi
    have r := rationalEq_symm (rationalEq_trans
      (rationalEq_of_eq (multiply_divide_cancel (inst2 f (var 0) (Syn.shift x)) _ (regular_at b hi)))
      (rationalEq_recode _))
    ipra_rw [product_succ,product_succ,product_succ,e] using [subst_rationalEq,subst_multiply]
    exact rationalEq_of_eq ((multiply_rationalEq_congr ih r).eqTrans (shuffle _ _ _ _))

theorem divide_one_of_quotient {a b c : PTm n} (h : Γ ⊢[PRAAx] rationalEq a (divide b c)) :
    Γ ⊢[PRAAx] divide a scalarOne ≐ divide b c := by
  refine (divide_rationalEq_congr (value_one two prime_two).andE₁ h (rationalEq_refl _)).eqTrans ?_
  refine (divide_multiply_right _ _ _).eqTrans (multiply_rationalEq_congr (rationalEq_refl _) ?_)
  exact divide_of_product (value_one two prime_two).andE₁
    (rationalEq_symm (rationalEq_trans (rationalEq_of_eq (multiply_one_right _))
      (rationalEq_recode _)))

#print axioms quotient_at
#print axioms quotient_regular
#print axioms product_of_quotients
#print axioms divide_one_of_quotient

end LeanProofs.IPRA.Analysis.RationalProductValues
