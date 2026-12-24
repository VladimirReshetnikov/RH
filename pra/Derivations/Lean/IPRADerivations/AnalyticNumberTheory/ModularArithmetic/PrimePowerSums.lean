import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerSumPermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveResidue
import IPRADerivations.DiophantineNumberTheory.FoldedResidues
import IPRADerivations.Core.PredecessorBounds

/-! # Vanishing of power sums over a prime field

A nonzero sum is fixed by multiplication by the corresponding power
of a primitive residue. Cancelling the sum shows that the exponent
is divisible by the order q−1 of the primitive residue. -/

set_option autoImplicit false
set_option maxHeartbeats 880000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Analysis.PowerSums (Bq)
open LeanProofs.IPRA.DiophantineNumberTheory.FoldedResidues (eq_of_dvd_lt_two)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k : PTm n}

theorem order_of_power_sum (hq : Γ ⊢[PRAAx] prime q)
    (live : Γ ⊢[PRAAx] neg (dvd q (ap2 (sumF Bq) q k))) :
    Γ ⊢[PRAAx] dvd (pred q) k := by
  have g := Gcd.coprime_symm (gcd_prime hq (primitive_seed_unit q hq).andE₂)
  have twist := power_sum_twist k hq.andE₁ g
  refine dvd_congr_left (primitive_seed_order q hq)
    (OrderDivides.order_dvd_of_pow g (prime_eq_succ_pred hq) ?_)
  refine Gcd.rem_mul_cancel_of_coprime (Gcd.coprime_symm (gcd_prime hq live)) ?_
  exact (rem_of_eq (mul_comm _ _)).eqTrans (twist.eqTrans (rem_of_eq (Common.mul_one_right _).eqSymm))

theorem power_sum_zero (hq : Γ ⊢[PRAAx] prime q)
    (miss : Γ ⊢[PRAAx] neg (dvd (pred q) k)) :
    Γ ⊢[PRAAx] dvd q (ap2 (sumF Bq) q k) :=
  .orE (eq_or_ne (rem (ap2 (sumF Bq) q k) q) zero) .hyp0
    (.botE _ (miss.wk.impE (order_of_power_sum hq.wk .hyp0)))

theorem power_sum_off (hq : Γ ⊢[PRAAx] prime q)
    (pos : Γ ⊢[PRAAx] le one k) (small : Γ ⊢[PRAAx] lt k (two * pred q))
    (miss : Γ ⊢[PRAAx] neg (k ≐ pred q)) :
    Γ ⊢[PRAAx] dvd q (ap2 (sumF Bq) q k) := by
  have hd := Common.one_le_pred hq.andE₁
  refine power_sum_zero hq (.impI (miss.wk.impE ?_))
  exact eq_of_dvd_lt_two (Common.pos_of_one_le hd.wk) .hyp0 (Common.pos_of_one_le pos.wk) small.wk

#print axioms order_of_power_sum
#print axioms power_sum_zero
#print axioms power_sum_off

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
