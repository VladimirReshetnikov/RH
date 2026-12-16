import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveLog
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerPrecision
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving

/-! # Square classes at odd prime powers

Raising a unit to p^(k−1) lifts its residue and preserves its
square class. This turns the logarithm modulo p into a prime-power
identity without a discrete logarithm modulo p^k. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem odd_power_square (x e : PTm n) (odd : Γ ⊢[PRAAx] par e ≐ one) :
    Γ ⊢[PRAAx] pw x e ≐ x * (pw x (half e) * pw x (half e)) := by
  have split : Γ ⊢[PRAAx] e ≐ one + (half e + half e) :=
    (odd_of odd).eqTrans (by ipra_ring)
  refine (congrAp2 powF split (.eqRefl _)).eqTrans ((pw_add _ _ _).eqTrans ?_)
  exact congrMul (pw_one x) (pw_add _ _ _)

theorem primitive_log_lift (p k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hk : Γ ⊢[PRAAx] le one k)
    (hx : Γ ⊢[PRAAx] neg (dvd p x)) :
    let G := teichmullerPower p k (primitiveSeed p)
    let u := pw x (half (pw p (pred k)))
    Γ ⊢[PRAAx] rem (pw G (primitiveLog p x)) (pw p k) ≐ rem (x * (u * u)) (pw p k) := by
  have hit := (primitive_log p x hp hx).andE₂
  have lift := teichmuller_congr p k _ _ hp.andE₁ hk hit
  exact (congrAp2 remF (teichmuller_power p k _ _).eqSymm (.eqRefl _)).eqTrans
    (lift.eqTrans (congrAp2 remF (odd_power_square x _ ((Mobius.rem_par _).eqSymm.eqTrans (odd_power p (pred k) odd))) (.eqRefl _)))

#print axioms odd_power_square
#print axioms primitive_log_lift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
