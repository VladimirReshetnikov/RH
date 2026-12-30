import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRelativeSum
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-! # Sum bounds with a common denominator and individual weights

An integral weight for each summand gives a bound in terms of
their total weight, even for a nonuniform sampling rule. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open ComplexLogarithmRemainder (normSq_zero)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (zero_represents)
open GaussianRationalMetric (bounded subst_bounded bounded_of_cleared)
open GaussianRationalPowerDifference (bounded_sum_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 2} {N x y B T : PTm n}

theorem weighted_total (ht : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      bounded (inst2 f (var 0) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y) * Syn.shift B) (Syn.shift T))) :
    Γ ⊢[PRAAx] bounded (sum f N x) (ap2 (sumF g) N y * B) T := by
  ipra_induct_upto N (le_QF _ _) using [subst_bounded,subst_sum,subst_ap2,PTm.subst_mul]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero] using [subst_bounded]
    refine bounded_of_cleared _ _ _ _ _ (le_refl one) ht (zero_represents one) ?_
    ipra_rw [normSq_zero,mul_zero] using [subst_le]
    exact zero_le _
  · ipra_rw [GaussianRationalFiniteSum.sum_succ,sum_succ',add_mul] using [subst_bounded]
    exact bounded_sum_same _ _ _ _ _ (Order.shift_one_le ht).wk.wk Prf.hyp1 h.atBoundedStep

#print axioms weighted_total

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
