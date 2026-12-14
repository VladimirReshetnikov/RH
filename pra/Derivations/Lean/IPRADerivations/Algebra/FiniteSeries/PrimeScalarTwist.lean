import IPRADerivations.Algebra.FiniteSeries.LiftedTwistFactor
import IPRADerivations.Algebra.FiniteSeries.PrimeCharacter

/-! # The scalar twist of weight two

For a nonzero class w modulo p, the weight w^(p−3) is inverse
to w². The coefficient lift of the scalar w agrees with its
prime-field lift by coherence of the Teichmüller representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (teichmuller_coherent teichmullerPower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_weight_square (p w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hw : Γ ⊢[PRAAx] neg (dvd p w)) :
    Γ ⊢[PRAAx] rem (inverseWeight p w * (w*w)) p ≐ one := by
  have e : Γ ⊢[PRAAx] p ≐ succ (succ (succ (monus p (succ two)))) :=
    (eq_add_of_le h3).eqTrans (by ipra_ring)
  have idx : Γ ⊢[PRAAx] pred (pred (pred p)) + two ≐ pred p := by
    ipra_rw [e,pred_succ,pred_succ,pred_succ]
    ipra_ring
  unfold inverseWeight
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans
    ((RSA.fermat_unit_at hp hw).eqTrans (Euler.rem_small hp.andE₁ hp.andE₁))
  exact (congrMul (.eqRefl _) (Common.pw_two w).eqSymm).eqTrans
    ((pw_add _ _ _).eqSymm.eqTrans (congrAp2 powF idx (.eqRefl _)))

variable [Coefficients] [ModularCoefficients]

theorem coeff_lift_scalar (p k F R S w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hw : Γ ⊢[PRAAx] neg (dvd p w)) :
    Γ ⊢[PRAAx] coeffLift p k F R S (coeffScalar (pw p k) F R S w) ≐ primeLift p k F R S w := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have room := le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left k hk))
    (le_succ_self _)
  have high := teichmuller_coherent p k (succ (k*k)) w hp hk room hw
  unfold teichmullerPower at high
  ipra_rw [pred_succ] at high using [rem,pw]
  refine (coeff_scalar_power _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine coeff_scalar_congr _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_rw [pw_pow] using [rem,pw]
  exact high

#print axioms inverse_weight_square
#print axioms coeff_lift_scalar

end LeanProofs.IPRA.Algebra.FiniteSeries
