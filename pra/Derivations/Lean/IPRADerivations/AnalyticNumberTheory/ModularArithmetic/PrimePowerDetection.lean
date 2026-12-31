import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerComponents
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueDifference
import IPRADerivations.Core.InductTactics

/-! # Detecting congruence on prime-power components

For a positive modulus K, equality of residues on each p-part for primes
up to K implies equality modulo K. Neither input needs to be reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compare valuations with those of w + K so the test also covers w = 0. -/
theorem dvd_of_parts (K w : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
      dvd (primePart (var 0) (Syn.shift K)) (Syn.shift w))) :
    Γ ⊢[PRAAx] dvd K w := by
  have hw := le_trans hk (le_add_left K w)
  refine dvd_sub_all (BinomialLcm.dvd_of_all_val_le (Common.pos_of_one_le hk)
    (Common.pos_of_one_le hw) ?_) (dvd_refl K)
  ipra_enter [test] with [hk,hw]
  have hp := Valuation.prime_of_isP test
  ipra_cases (lt_or_le (Syn.shift K) (var 0)) as [high,low] with [hp,hk,hw]
  · have z := ValuationMul.val_zero_of_not_dvd hp.andE₁ (Common.pos_of_one_le hk)
      (Common.not_dvd_of_lt hk high)
    exact le_congr z.eqSymm (.eqRefl _) (zero_le _)
  · have d := (h.allOpen.wk.wk.impE (Order.lt_succ_of_le low)).impE hp
    exact Valuation.exponent_le_of_dvd hp.andE₁ (Common.pos_of_one_le hw)
      (dvd_add_all d (part_dvd _ _))

theorem detect (K a b : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
      rem (Syn.shift a) (primePart (var 0) (Syn.shift K)) ≐
        rem (Syn.shift b) (primePart (var 0) (Syn.shift K)))) :
    Γ ⊢[PRAAx] rem a K ≐ rem b K := by
  have e := difference_balance K a b _ hk (.eqRefl _)
  refine e.eqSymm.eqTrans (rem_add_of_dvd b (dvd_of_parts K _ hk ?_))
  ipra_enter [ltp,hp] with [hk,e] using [rem]
  exact balance_zero _ _ _ _ _ hk (part_positive _ _ hp) (part_dvd _ _) e
    ((h.allOpen.wk.wk.impE ltp).impE hp)

#print axioms dvd_of_parts
#print axioms detect

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
