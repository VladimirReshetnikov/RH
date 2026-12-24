import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerExponent
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerFixedPoint
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueSumPermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveResidue
import IPRADerivations.Analysis.RationalArithmetic.Powers.PowerSums

/-! # Complete power sums lifted from a prime field

The interval still has length q. Raising to the lifted exponent
preserves products modulo q^k, even though the permutation of the
arguments reduces them modulo q. Thus the usual vanishing argument
works at every finite precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Analysis.PowerSums (Bq inst2_B)
open NaturalAffinePermutation (rem_sum_eq_of_unit)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k g e : PTm n}

theorem lifted_twist (e : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hk : Γ ⊢[PRAAx] le one k) (hg : Γ ⊢[PRAAx] gcd g q ≐ one) :
    Γ ⊢[PRAAx] rem (pw g (liftExponent q k e) * ap2 (sumF Bq) q (liftExponent q k e)) (pw q k) ≐
      rem (ap2 (sumF Bq) q (liftExponent q k e)) (pw q k) := by
  have pos := Common.pos_pw (Common.pos_of_two_le hq) k
  refine Prf.eqSymm (Prf.eqTrans ?_ (rem_of_eq
    (PairedSum.sum_scale Bq q (pw g (liftExponent q k e)) (liftExponent q k e))))
  refine rem_sum_eq_of_unit _ _ _ _ (le_trans Common.one_le_two hq) hg pos ?_
  ipra_enter [_hi] with [hq,hk] using [subst_pairT,pw,subst_ap2,subst_liftExponent]
  rw [inst2_B]
  refine (lift_congr _ hq hk (Division.rem_idempotent (Common.pos_of_two_le hq))).eqTrans ?_
  refine (rem_of_eq (pw_mul_bases _ _ _)).eqTrans (rem_of_eq ?_)
  refine Prf.eqSymm ((PairedSum.scale_at _ _ _ _).eqTrans ?_)
  rw [inst2_B]
  exact .eqRefl _

theorem lifted_sum_zero (hq : Γ ⊢[PRAAx] prime q) (hk : Γ ⊢[PRAAx] le one k)
    (miss : Γ ⊢[PRAAx] neg (dvd (pred q) e)) :
    Γ ⊢[PRAAx] dvd (pw q k) (ap2 (sumF Bq) q (liftExponent q k e)) := by
  have g := Gcd.coprime_symm (gcd_prime hq (primitive_seed_unit q hq).andE₂)
  have pos := Common.one_le_of_pos (Euler.pos_of_cop hq.andE₁ g)
  refine fixed_multiple hq (pw_one_le pos _) ?_ (lifted_twist e hq.andE₁ hk g)
  refine .impI (miss.wk.impE (dvd_congr_left (primitive_seed_order _ hq).wk
    (OrderDivides.order_dvd_of_pow g.wk (prime_eq_succ_pred hq).wk ?_)))
  exact (lift_residue k e _ hq.wk).eqSymm.eqTrans .hyp0

#print axioms lifted_twist
#print axioms lifted_sum_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
