import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # A collision before a prime period forces a fixed point

No cancellation of the starting label w is needed. A return after j−i
steps can be iterated by the inverse of j−i modulo the prime period. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePeriodCollision

open_ipra
open Primes (prime)
open ModularArithmetic (prime_inverse_of_lt)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_pow_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fixed_power {w x M : PTm n} (k : PTm n)
    (h : Γ ⊢[PRAAx] rem (w*x) M ≐ rem w M) :
    Γ ⊢[PRAAx] rem (w*pw x k) M ≐ rem w M := by
  ipra_induct k using [rem,pw]
  · ipra_rw [pw_zero,Common.mul_one_right] using [rem]
  · ipra_step [ih] with [h] using [rem,pw]
    ipra_rw [pw_succ,← mul_assoc] using [rem]
    exact (Division.rem_mul_congr_all ih (.eqRefl _)).eqTrans h

theorem power_at_one {q M r k : PTm n} (hm : Γ ⊢[PRAAx] le one M)
    (period : Γ ⊢[PRAAx] rem (pw q r) M ≐ rem one M) (e : Γ ⊢[PRAAx] rem k r ≐ one) :
    Γ ⊢[PRAAx] rem (pw q k) M ≐ rem q M := by
  have split := (div_mod_eq k r).eqTrans (congrAdd (.eqRefl _) e)
  have cycles := (rem_pow_congr (Common.pos_of_one_le hm) period (quo k r)).eqTrans
    (rem_of_eq (pw_base_one _))
  ipra_rw [split,pw_add,← pw_pow,pw_one] using [rem,pw]
  exact (Division.rem_mul_congr_all cycles (.eqRefl (rem q M))).eqTrans (rem_of_eq (one_mul q))

theorem fixed_difference {q M r w i j : PTm n}
    (period : Γ ⊢[PRAAx] rem (pw q r) M ≐ rem one M)
    (hij : Γ ⊢[PRAAx] le i j) (hir : Γ ⊢[PRAAx] le i r)
    (hit : Γ ⊢[PRAAx] rem (w*pw q i) M ≐ rem (w*pw q j) M) :
    Γ ⊢[PRAAx] rem (w*pw q (monus j i)) M ≐ rem w M := by
  let t := monus r i
  have rest : Γ ⊢[PRAAx] i+t ≐ r := (eq_add_of_le hir).eqSymm
  have back : Γ ⊢[PRAAx] rem (w*pw q i*pw q t) M ≐ rem w M := by
    ipra_rw [mul_assoc,← pw_add,rest] using [rem,pw]
    exact (Division.rem_mul_congr_all (.eqRefl (rem w M)) period).eqTrans (rem_of_eq (Common.mul_one_right w))
  have swap : Γ ⊢[PRAAx] w*pw q j*pw q t ≐ w*pw q i*pw q t*pw q (monus j i) := by
    have e := (congrAp2 powF (eq_add_of_le hij) (.eqRefl q)).eqTrans (pw_add _ _ _)
    ipra_rw [e]
    ipra_ring
  have carry := Division.rem_mul_congr_all hit (.eqRefl (rem (pw q t) M))
  exact (Division.rem_mul_congr_all back.eqSymm (.eqRefl (rem (pw q (monus j i)) M))).eqTrans
    ((rem_of_eq swap.eqSymm).eqTrans (carry.eqSymm.eqTrans back))

theorem fixed_of_collision (r M q w i j : PTm n) (hr : Γ ⊢[PRAAx] prime r)
    (hm : Γ ⊢[PRAAx] le one M) (period : Γ ⊢[PRAAx] rem (pw q r) M ≐ rem one M)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j r)
    (hit : Γ ⊢[PRAAx] rem (w*pw q i) M ≐ rem (w*pw q j) M) :
    Γ ⊢[PRAAx] rem (w*q) M ≐ rem w M := by
  have step := fixed_difference period (le_of_lt hij) (le_trans (le_of_lt hij) (le_of_lt hj)) hit
  have inv := prime_inverse_of_lt hr (Common.one_le_monus_of_lt i j hij)
    (lt_of_le_of_lt (Common.monus_le_self j i) hj)
  let k := PowerResidue.res (monus j i) r one
  have eq := (rem_of_eq (pw_pow q (monus j i) k)).eqTrans (power_at_one hm period inv)
  exact (Division.rem_mul_congr_all (.eqRefl (rem w M)) eq.eqSymm).eqTrans (fixed_power k step)

#print axioms fixed_of_collision

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePeriodCollision
