import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Binomial

/-! Frobenius is additive. For a nonzero first summand a,
factor a out and use the binomial calculation for 1+x. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a b : PTm n}

private theorem factor (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (z : PTm n) :
    Γ ⊢[PRAAx] plus p d a (mul p d H a z) ≐ mul p d H a (plus p d one z) := by
  ipra_rw [distribute h,right_one h ha] using [subst_plus]

theorem by_factor (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) :
    Γ ⊢[PRAAx] power p d H (plus p d a (mul p d H a b)) p ≐
      plus p d (power p d H a p) (power p d H (mul p d H a b) p) := by
  ipra_rw [factor h ha,power_product h ha (plus_lt h (identity h).andE₁ hb),
    shift_power h hb,power_product h ha hb,factor h (power_lt h a p)] using [subst_power,subst_mul,subst_plus]

theorem frobenius_add (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) :
    Γ ⊢[PRAAx] power p d H (plus p d a b) p ≐
      plus p d (power p d H a p) (power p d H b p) := by
  ipra_cases (eq_or_ne a zero) as [z,nz] with [h,ha,hb]
  · have f := scalar_fixed h (pos h)
    ipra_rw [z,zero_plus h hb,f,zero_plus h (power_lt h b p)] using [subst_plus,subst_power]
  have u := back_mem h (.andI ha nz)
  have t := by_factor h ha (bound h b (back p d H a))
  have e := (comm h a (mul p d H b (back p d H a))).eqTrans (assoc h hb u.andE₁ ha)
  ipra_rw [back_mul h (.andI ha nz),right_one h hb] at e using [subst_mul]
  ipra_rw [e] at t using [subst_power,subst_plus]
  exact t

#print axioms by_factor
#print axioms frobenius_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
