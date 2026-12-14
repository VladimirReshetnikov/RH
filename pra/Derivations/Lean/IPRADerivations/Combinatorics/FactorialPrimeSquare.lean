import IPRADerivations.Combinatorics.KummerDigits
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-! # The prime-power part of a factorial at a prime square

The base-`p` digit sum of `p^k` is one. At `k = 2` Legendre's formula
therefore gives exactly `p + 1` factors of `p` in `(p²)!`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.FactorialPrimeSquare

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val lt_pw cof_eq cof_not_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')
open KummerDigits (ds legendre_sum)
open LegendreDigits (dB_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

/-- All digits of a power below the leading digit vanish. -/
private theorem digit_below {j k : PTm n} (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] inst2 LegendreDigits.dB j (pairT p (pw p k)) ≐ zero := by
  have h := Common.pos_of_two_le hp
  have e := eq_of_dvd' (Common.pos_pw h (succ j)) (LegendreFact.pw_dvd_pw h hj)
  refine (dB_at _ _ _).eqTrans (dvd_of_eq' h (w := quo (pw p k) (pw p (succ j))) ?_)
  refine Division.quo_eq_mul (Common.pos_pw h j) (e.eqTrans ?_)
  exact (congrMul (pw_succ _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _)

theorem digit_sum_power (hp : Γ ⊢[PRAAx] le two p) (k : PTm n) :
    Γ ⊢[PRAAx] ds p (pw p k) ≐ one := by
  have h := Common.pos_of_two_le hp
  refine (sum_cut_at LegendreDigits.dB (lt_pw hp k) ?_).eqTrans ?_
  · ipra_enter with [hp, h]
    refine (dB_at _ _ _).eqTrans ?_
    have z := LegendreDigits.quo_small (Common.pos_pw h _)
      (pw_lt_exp hp (le_add_right (succ (Syn.shift k)) (var 0)))
    exact (congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _)
  · refine (sum_succ' _ _ _).eqTrans ((congrAdd ?_ ?_).eqTrans (zero_add _))
    · refine sum_zero_of_bounded _ _ _ ?_
      ipra_enter [hj] with [hp]
      exact digit_below hp hj
    · refine (dB_at _ _ _).eqTrans ?_
      have e := Division.quo_eq_mul (x := pw p k) (q := one) (Common.pos_pw h k) (by ipra_ring)
      exact (congrAp2 remF e (.eqRefl _)).eqTrans (Division.div_mod_of_lt h hp).andE₂

theorem val_fact_prime_square (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p (fact (p * p)) ≐ p + one := by
  have digit : Γ ⊢[PRAAx] ds p (p * p) ≐ one := by
    have e := (Common.pw_two (Γ := Γ) p).eqSymm
    exact (congrAp2 (sumF LegendreDigits.dB) e (Common.congrPairT (.eqRefl _) e)).eqTrans
      (digit_sum_power hp.andE₁ two)
  refine Common.mul_cancel_eq (Common.pos_of_one_le (Common.one_le_monus_of_lt one p hp.andE₁)) ?_
  ipra_lc natEq (legendre_sum hp (p * p)) - natEq digit +
    Groth.ι (IPRA.Q.mk Γ (p + one)) * natEq (eq_add_of_le (le_trans Common.one_le_two hp.andE₁))

theorem fact_prime_square_eq (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] fact (p * p) ≐ pw p (p + one) * quo (fact (p * p)) (pw p (p + one)) := by
  ipra_rw [← val_fact_prime_square hp]
  exact cof_eq hp.andE₁

theorem fact_prime_square_cofactor_nonzero (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] neg (rem (quo (fact (p * p)) (pw p (p + one))) p ≐ zero) := by
  ipra_rw [← val_fact_prime_square hp]
  exact cof_not_dvd hp.andE₁ (fact_pos _)

#print axioms digit_sum_power
#print axioms val_fact_prime_square
#print axioms fact_prime_square_eq
#print axioms fact_prime_square_cofactor_nonzero

end LeanProofs.IPRA.Combinatorics.FactorialPrimeSquare
