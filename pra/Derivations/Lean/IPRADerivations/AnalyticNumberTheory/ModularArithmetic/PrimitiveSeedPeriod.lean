import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitivePowerPeriod
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveResidue

/-! # Primitive roots for each unit exponent at a divisor of q − 1

Raising a root of exact order h M to the h-th power gives order M.
A further exponent coprime to M preserves that order. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open OrderDivides (order_dvd_of_pow)
open CoprimePowerProjections (power_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q w h M u : PTm n}

theorem primitive_seed_period (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] primitivePeriod q (primitiveSeed q) (pred q) := by
  refine .andI ((RSA.fermat_unit_at hq (primitive_seed_unit q hq).andE₂).eqTrans
    (Euler.rem_small hq.andE₁ hq.andE₁)) ?_
  ipra_enter [hit] with [hq] using [Fermat.subst_prime,subst_primitiveSeed,dvd,rem,pw,subst_ap2]
  have cop := Gcd.coprime_symm (gcd_prime hq (primitive_seed_unit _ hq).andE₂)
  have d := order_dvd_of_pow cop (prime_eq_succ_pred hq)
    (hit.eqTrans (Euler.rem_small hq.andE₁ hq.andE₁).eqSymm)
  ipra_rw [primitive_seed_order _ hq] at d using [dvd]
  exact d

theorem primitive_period_stride (hh : Γ ⊢[PRAAx] le one h)
    (p : Γ ⊢[PRAAx] primitivePeriod q w (h*M)) :
    Γ ⊢[PRAAx] primitivePeriod q (pw w h) M := by
  refine .andI ((rem_of_eq (pw_pow w h M)).eqTrans p.andE₁) ?_
  ipra_enter [hit] with [hh,p] using [subst_primitivePeriod,dvd,rem,pw,subst_ap2]
  have d := primitive_period_dvd p ((rem_of_eq (pw_pow _ _ _).eqSymm).eqTrans hit)
  exact dvd_of_multiple (Common.mul_cancel_eq (Common.pos_of_one_le hh)
    ((factor_of_dvd d).eqTrans (mul_assoc _ _ _)))

theorem primitive_period_unit (hq : Γ ⊢[PRAAx] le two q)
    (p : Γ ⊢[PRAAx] primitivePeriod q w M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] primitivePeriod q (pw w u) M := by
  have d := dvd_of_multiple (Γ := Γ) (mul_comm u M)
  refine .andI ((rem_of_eq (pw_pow w u M)).eqTrans
    ((power_congr hq p.andE₁ (d.eqTrans (rem_zero M).eqSymm)).eqTrans
      ((rem_of_eq (pw_zero _)).eqTrans (Euler.rem_small hq hq)))) ?_
  ipra_enter [hit] with [p,hu] using [subst_primitivePeriod,↓Gcd.subst_gcd,dvd,rem,pw,subst_ap2]
  exact Gcd.gauss (Gcd.coprime_symm hu)
    (primitive_period_dvd p ((rem_of_eq (pw_pow _ _ _).eqSymm).eqTrans hit))

theorem primitive_step_order (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] primitivePeriod q (pw (primitiveSeed q) (h*u)) M := by
  ipra_rw [← pw_pow (primitiveSeed q) h u] using [subst_primitivePeriod]
  exact primitive_period_unit hq.andE₁
    (primitive_period_stride hh (primitive_period_congr level (primitive_seed_period hq))) hu

#print axioms primitive_seed_period
#print axioms primitive_period_stride
#print axioms primitive_period_unit
#print axioms primitive_step_order

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
