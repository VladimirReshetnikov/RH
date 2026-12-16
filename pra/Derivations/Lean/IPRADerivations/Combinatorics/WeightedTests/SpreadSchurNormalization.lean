import IPRADerivations.Foundations.PowerTactics

/-! # Clear the product of the local minor norms

A lower bound on the product suffices. The correction T for the
top cell cancels on both sides. The even exponent allows the last
square root to be removed without rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M b j k f h d v A B U V I J m R D : PTm n}

variable {X T B₀ x y u w : PTm n}

theorem normalize
    (hy : Γ ⊢[PRAAx] le one y) (hx : Γ ⊢[PRAAx] le one X)
    (ht : Γ ⊢[PRAAx] le one T) (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (minor : Γ ⊢[PRAAx] le (X*pw T (two*f)*y) x)
    (product : Γ ⊢[PRAAx] le (pw (u*pw M (two*j*k*f)) two * pw x (j+k))
      (pw (w*pw B₀ (j*f)*pw (pw b (num 13)) (j*k*f)*pw T (k*f)) two * pw y (j+k))) :
    Γ ⊢[PRAAx] le (pw M (two*j*(k*f))*pw X (quo k two)*u)
      (w*pw B₀ (j*f)*pw (pw b (num 13)) (j*(k*f))) := by
  have lower : Γ ⊢[PRAAx] le y x :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right y
      (Common.one_le_mul _ _ hx (pw_one_le ht _)))) minor
  have gain : Γ ⊢[PRAAx] le (pw y (j+k)*pw T (two*k*f)*pw X k) (pw x (j+k)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq)
      (Common.mul_le_mul (pw_le_pw j lower) (pw_le_pw k minor))
  have square : Γ ⊢[PRAAx] pw X k ≐ pw (pw X (quo k two)) two := by
    refine Prf.eqTrans (t := pw X (two*quo k two)) (by ipra_rw [← even]) ?_
    ipra_pow_eq
  ipra_rw [square] at gain
  apply PowerTactics.pt_le_of_pw_le_pw Common.one_le_two
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (pw_one_le hy (j+k)) (pw_one_le ht (two*k*f)))
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (le_trans (mul_le_mul_left _ gain) product)

#print axioms normalize

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
