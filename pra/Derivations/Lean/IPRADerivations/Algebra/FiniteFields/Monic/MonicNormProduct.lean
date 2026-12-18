import IPRADerivations.Algebra.FiniteFields.Words.NormIndex
import IPRADerivations.Algebra.FiniteFields.Monic.MonicCompare

/-! # The constant term of a product of Frobenius factors

At zero the product over the first k conjugates is (−1)^k times the
power with exponent 1+p+⋯+p^(k−1). The sign is a unit also for p = 2. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H a u b c z : PTm n}

theorem opposite_cancel (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] plus p d (opposite p d a) a ≐ zero :=
  (swap h _ _).eqTrans ((minus_eq h ha a).eqTrans (minus_self h _))

theorem opposite_mul (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] minus p d zero a ≐ mul p d H (opposite p d one) a := by
  refine cancel_plus h (opposite_lt h ha) (bound h _ _)
    ((opposite_cancel h ha).eqTrans (Prf.eqSymm ?_))
  refine (congr_plus _ _ (comm h _ _) (right_one h ha).eqSymm).eqTrans
    ((distribute h _ _ _).eqSymm.eqTrans ?_)
  ipra_rw [opposite_cancel h (identity h).andE₁,right_zero h] using [subst_mul]

theorem sign_unit (h : Γ ⊢[PRAAx] valid p d H) (k : PTm n) :
    Γ ⊢[PRAAx] member p d (power p d H (opposite p d one) k) :=
  power_mem h (minus_mem h (zero_lt_pw (pos h) d) (identity h).andE₁
    (.impI ((identity h).andE₂.wk.impE Prf.hyp0.eqSymm))) k

private theorem regroup (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (hc : Γ ⊢[PRAAx] lt c (pw p d)) (hz : Γ ⊢[PRAAx] lt z (pw p d)) :
    Γ ⊢[PRAAx] mul p d H (mul p d H a b) (mul p d H c z) ≐
      mul p d H (mul p d H a c) (mul p d H b z) :=
  (assoc h ha hb (bound h _ _)).eqTrans
    ((mul_congr_right _ _ _ _ (interchange h hb hc hz)).eqTrans (assoc h ha hc (bound h _ _)).eqSymm)

theorem product_zero (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) (k : PTm n) :
    Γ ⊢[PRAAx] product p d H u zero k ≐
      mul p d H (power p d H (opposite p d one) k) (power p d H u (normIndex p k)) := by
  ipra_induct k using [subst_product,subst_mul,subst_power,subst_normIndex,subst_opposite]
  · ipra_rw [empty,normIndex_zero,initial,initial] using [subst_mul,subst_power]
    exact (left_one h (identity h).andE₁).eqSymm
  · ipra_step [ih] with [h,hu] using
      [subst_valid,subst_product,subst_mul,subst_power,subst_normIndex,subst_opposite]
    ipra_rw [extend,ih,advance,normIndex_succ,power_add h hu] using [subst_mul,subst_power]
    unfold conjugate
    ipra_rw [opposite_mul h (power_lt h _ _)] using [subst_mul]
    exact regroup h (power_lt h _ _) (power_lt h _ _) (opposite_lt h (identity h).andE₁)
      (power_lt h _ _)

#print axioms opposite_mul
#print axioms sign_unit
#print axioms product_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
