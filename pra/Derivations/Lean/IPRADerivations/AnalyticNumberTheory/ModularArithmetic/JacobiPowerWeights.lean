import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.LiftedPowerSums
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiProduct

/-! # Evaluating the power counts in a Jacobi product

Use a lifted power as the weight on residues. Each of the two
exceptional columns then has zero total modulo q^k unless its
exponent is divisible by the order of the prime-field unit group. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open LeanProofs.IPRA.Analysis.PowerSums (Bq inst2_B)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_sum_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k j e : PTm n}

private theorem lifted_power (j e a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] rem (inst2 (powers Bq) a (data q j (liftExponent q k e))) (pw q k) ≐
      rem (inst2 Bq a (liftExponent q k (j*e))) (pw q k) := by
  refine (rem_of_eq (powers_at _ _ _ _ _)).eqTrans ?_
  rw [inst2_B,inst2_B]
  refine (lift_congr _ hq hk (Division.rem_idempotent (Common.pos_of_two_le hq))).eqTrans ?_
  exact rem_of_eq ((pw_pow _ _ _).eqTrans (congrAp2 powF (lift_mul _ _ _ _) (.eqRefl _)))

theorem power_total_zero (hq : Γ ⊢[PRAAx] prime q) (hk : Γ ⊢[PRAAx] le one k)
    (miss : Γ ⊢[PRAAx] neg (dvd (pred q) (j*e))) :
    Γ ⊢[PRAAx] dvd (pw q k) (powerTotal Bq q j (liftExponent q k e)) := by
  refine Prf.eqTrans ?_ (lifted_sum_zero hq hk miss)
  refine rem_sum_congr _ _ (Common.pos_pw (prime_eq_succ_pred hq) k) ?_
  ipra_enter [_ha] with [hq,hk] using [Fermat.subst_prime,subst_data,subst_liftExponent,pw,subst_ap2]
  exact lifted_power _ _ _ hq.andE₁ hk

theorem power_identity (N : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hj : Γ ⊢[PRAAx] le one j) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] powerTotal Bq q (succ j) N + powerTotal Bq q j N + productTotal Bq q j N ≐
      q + monus q two * ap2 (sumF Bq) q N := by
  refine (product_identity Bq N hq hj ?_).eqTrans ?_
  · rw [inst2_B]
    exact Common.pw_zero_base (Common.pos_of_one_le hn)
  · rw [inst2_B]
    exact congrAdd ((congrMul (.eqRefl _) (pw_base_one N)).eqTrans (Common.mul_one_right _)) (.eqRefl _)

#print axioms power_total_zero
#print axioms power_identity

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
