import IPRADerivations.Analysis.RationalArithmetic.Powers.PowerSums
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RSA
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Core.PredecessorBounds

/-! # The Fermat power sum over a prime field

The term at zero vanishes since the exponent q−1 is positive.
Each of the remaining q−1 terms is congruent to one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Analysis.PowerSums (Bq inst2_B inst2_Bsh)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q : PTm n}

theorem fermat_power_sum (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] rem (ap2 (sumF Bq) q (pred q)) q ≐ rem (pred q) q := by
  have pos := prime_eq_succ_pred hq
  have first : Γ ⊢[PRAAx] inst2 Bq zero (pred q) ≐ zero := by
    rw [inst2_B]
    exact Common.pw_zero_base (Common.pos_of_one_le (Common.one_le_pred hq.andE₁))
  have tail := (congrAp2 (sumF Bq) pos (.eqRefl (pred q))).eqTrans
    ((sum_shift Bq (pred q) (pred q)).eqTrans
      ((congrAdd first (.eqRefl _)).eqTrans (zero_add _)))
  refine (rem_of_eq tail).eqTrans (Prf.eqTrans ?_
    (rem_of_eq ((sum_const_param (pred q) one).eqTrans (Common.mul_one_right _))))
  refine Foundations.ChineseRemainder.rem_sum_congr _ _ pos ?_
  ipra_enter [hi] with [hq] using [Fermat.subst_prime]
  rw [inst2_Bsh]
  exact RSA.fermat_unit_at hq (Common.not_dvd_of_lt (Common.one_le_succ _)
    (lt_of_le_of_lt hi (Common.pred_lt (prime_eq_succ_pred hq))))

#print axioms fermat_power_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
