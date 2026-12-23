import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiRange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicOddPower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.HalfPeriodBit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving

/-! # Size of a modulus with a dyadic obstruction

If a power of two divides D and misses p + 1, then D is even.
When p is a unit modulo D it is therefore odd. The missing power
must then be at least four, which bounds both D and its totient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.DyadicConductor

open_ipra
open OddPowerPeriod (width divides)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D j : PTm n}

theorem even (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one)))
    (large : Γ ⊢[PRAAx] dvd (pw two j) D) :
    Γ ⊢[PRAAx] dvd two D :=
  dvd_trans_all (dvd_mul_all (width p) (dvd_refl two)) (divides p D j small large)

theorem four_dvd (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D) :
    Γ ⊢[PRAAx] dvd (pw two two) D := by
  have odd := HalfPeriodBit.odd_of_unit (even small large) cop
  have hit := dvd_of_multiple (ModularArithmetic.twice_half_unit p odd).eqSymm
  have pos : Γ ⊢[PRAAx] le one (p+one) := le_add_left _ _
  have lo := Valuation.val_eq_succ_pred_of_dvd (le_refl two) (Common.pos_of_one_le pos) hit
  have step : Γ ⊢[PRAAx] le two j :=
    lt_of_le_of_lt (Common.one_le_of_pos lo) (Valuation.val_lt_of_not_dvd small)
  exact dvd_trans_all (Common.pw_dvd_of_le two step) large

theorem three_le (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D) :
    Γ ⊢[PRAAx] le (succ two) D :=
  lt_of_lt_of_le (Valuation.lt_pw (le_refl two) two)
    (dvd_le_of_pos (four_dvd cop small large) (Common.pos_of_one_le hD))

theorem phi_range (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D) :
    Γ ⊢[PRAAx] le two (phi D) ⋏ le (phi D + phi D) D := by
  have h := three_le hD cop small large
  exact .andI (Totient.two_le_phi h) (Totient.phi_add_phi_le (le_of_lt h) (even small large))

#print axioms even
#print axioms four_dvd
#print axioms three_le
#print axioms phi_range

end LeanProofs.IPRA.AnalyticNumberTheory.DyadicConductor
