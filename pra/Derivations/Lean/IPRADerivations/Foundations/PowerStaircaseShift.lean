import IPRADerivations.Foundations.PowerStaircase

/-! # Shifting a product of consecutive powers by an odd length

The exponents in an interval of length 2r+1 average to its midpoint.
Increasing the length by two at each step avoids division by two. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.Foundations.PowerStaircase

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem odd_step (p k r : PTm n)
    (h : Γ ⊢[PRAAx] staircase p (k+(two*r+one)) ≐
      staircase p k * pw p ((k+r)*(two*r+one))) :
    Γ ⊢[PRAAx] staircase p (k+(two*succ r+one)) ≐
      staircase p k * pw p ((k+succ r)*(two*succ r+one)) := by
  have e : Γ ⊢[PRAAx] k+(two*succ r+one) ≐ succ (succ (k+(two*r+one))) := by ipra_ring
  ipra_rw [e,stair_succ,stair_succ,h] using [subst_staircase]
  ipra_pow_eq

theorem odd_shift (p k r : PTm n) :
    Γ ⊢[PRAAx] staircase p (k+(two*r+one)) ≐
      staircase p k * pw p ((k+r)*(two*r+one)) := by
  ipra_induct r using [subst_staircase]
  · have e : Γ ⊢[PRAAx] k+(two*zero+one) ≐ succ k := by ipra_ring
    ipra_rw [e,stair_succ] using [subst_staircase]
    ipra_pow_eq
  · ipra_step [ih]
    exact odd_step _ _ _ ih

#print axioms odd_shift

end LeanProofs.IPRA.Foundations.PowerStaircase
