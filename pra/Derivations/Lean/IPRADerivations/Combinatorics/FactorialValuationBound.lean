import IPRADerivations.Combinatorics.KummerDigits

/-!
# A strict bound on the valuation of a factorial

For positive `j` the base-`p` digit at index `v_p(j)` is nonzero. Thus
the digit sum in Legendre's formula contributes at least one, even for
`p = 2`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.FactorialValuationBound

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open KummerDigits (ds legendre_sum)
open LegendreDigits (dB_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem digit_sum_positive (p j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] le one j) : Γ ⊢[PRAAx] le one (ds p j) := by
  have pos := Common.pos_of_one_le hj
  have index := lt_of_lt_of_le (lt_pw hp (val p j)) (dvd_le' (pw_val_pos hp) val_dvd pos)
  have digit := Common.one_le_of_pos (cof_rem_eq_succ_pred hp pos)
  exact le_trans digit (le_congr (dB_at _ _ _) (.eqRefl _) (term_le_sum LegendreDigits.dB index))

theorem factorial_valuation_lt (p j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le one j) : Γ ⊢[PRAAx] lt (val p (fact j)) j := by
  have low := Common.one_le_monus_of_lt _ _ hp.andE₁
  have mul := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (val p (fact j)) low)
  exact le_congr (by ipra_ring) (legendre_sum hp j)
    (Common.add_le_add (digit_sum_positive p j hp.andE₁ hj) mul)

#print axioms digit_sum_positive
#print axioms factorial_valuation_lt

end LeanProofs.IPRA.Combinatorics.FactorialValuationBound
