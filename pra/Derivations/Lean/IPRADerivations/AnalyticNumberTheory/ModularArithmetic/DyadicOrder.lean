import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.HalfPeriodBit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeOrder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul

/-! # A dyadic divisor of every return time

An odd p outside the two classes ±1 modulo 2^j has a square
whose order modulo any multiple of 2^(2j+k) is divisible by
2^k. It suffices to find one divisor of the modulus on which
the square has order exactly 2^k. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra
open DyadicGenerator (generator level level_power generator_coprime order_at_level rem_two_of_not_dvd)
open Valuation (val val_lt_of_not_dvd cof_eq cof_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace DyadicOrder

private theorem half_miss {a x d : PTm n} (miss : Γ ⊢[PRAAx] neg (dvd d x))
    (eq : Γ ⊢[PRAAx] a*two ≐ x) : Γ ⊢[PRAAx] neg (dvd d a) :=
  .impI (miss.wk.impE (dvd_congr eq.wk (dvd_mul_all two .hyp0)))

/-- A return of the square forces the stated factor of the exponent.
There is no primality assumption on p. -/
theorem dvd_square_return (p D j k e : PTm n)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (minus : Γ ⊢[PRAAx] neg (dvd (pw two j) (pred p)))
    (plus : Γ ⊢[PRAAx] neg (dvd (pw two j) (succ p)))
    (wide : Γ ⊢[PRAAx] dvd (pw two (two*j+k)) D)
    (ret : Γ ⊢[PRAAx] rem (pw (p*p) e) D ≐ rem one D) :
    Γ ⊢[PRAAx] dvd (pw two k) e := by
  let a := quo p two
  have split : Γ ⊢[PRAAx] p ≐ succ (two*a) :=
    ((div_mod_eq p two).eqTrans (congrAdd (.eqRefl _) odd)).eqTrans (succ_eq_add_one _).eqSymm
  have left := half_miss (a := a) minus
    ((mul_comm _ _).eqTrans ((pred_succ _).eqSymm.eqTrans (congrPred split).eqSymm))
  have right := half_miss (a := a+one) plus (by ipra_lc -natEq split)
  have ha : Γ ⊢[PRAAx] a ≐ succ (pred a) := by
    refine .orE (zero_or_succ a) (.botE _ ?_) .hyp0
    exact left.wk.impE (dvd_congr Prf.hyp0.eqSymm (rem_zero _))
  have hb : Γ ⊢[PRAAx] a+one ≐ succ (pred (a+one)) := Common.pos_of_one_le (le_add_left _ _)
  let v := val two (a*(a+one))
  let u := quo (a*(a+one)) (pw two v)
  have width : Γ ⊢[PRAAx] le (succ (succ (v+k))) (two*j+k) := by
    have sum : Γ ⊢[PRAAx] v ≐ val two a + val two (a+one) :=
      ValuationMul.val_mul PhiLower.prime_two ha hb
    ipra_rw [sum]
    ipra_le sl (val_lt_of_not_dvd left) + sl (val_lt_of_not_dvd right)
  have div := dvd_congr_left (level_power v k).eqSymm
    (dvd_trans_all (Common.pw_dvd_of_le two width) wide)
  have parts : Γ ⊢[PRAAx] a*(a+one) ≐ pw two v*u := cof_eq (le_refl _)
  have unit := rem_two_of_not_dvd u (cof_not_dvd (le_refl _) (Common.pos_mul ha hb))
  have square : Γ ⊢[PRAAx] p*p ≐ generator v u := by
    unfold generator level
    ipra_rw [add_zero v]
    ipra_lc (𝔞 p + 𝔞 (succ (two*a)))*natEq split + 𝔞 (two*two)*natEq parts
  have pos : Γ ⊢[PRAAx] level v k ≐ succ (pred (level v k)) :=
    Common.pos_mul (Common.pos_mul Common.two_pos Common.two_pos) (Common.pos_pw Common.two_pos _)
  refine dvd_congr_left (order_at_level v u k unit)
    (Order.order_dvd_of_pow (generator_coprime v u k) pos (rem_congr_of_dvd div ?_))
  exact (rem_of_eq (congrAp2 powF (.eqRefl e) square.eqSymm)).eqTrans ret

#print axioms dvd_square_return

end DyadicOrder

namespace OppositeOrder

/-- A return of −p gives a return of p² at the same exponent. -/
theorem dyadic_dvd (p D j k : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (minus : Γ ⊢[PRAAx] neg (dvd (pw two j) (pred p)))
    (plus : Γ ⊢[PRAAx] neg (dvd (pw two j) (succ p)))
    (wide : Γ ⊢[PRAAx] dvd (pw two (two*j+k)) D) :
    Γ ⊢[PRAAx] dvd (pw two k) (order p D) := by
  have hj := le_trans (Common.one_le_succ _) (val_lt_of_not_dvd minus)
  have hn := le_trans (Common.one_le_two_mul j hj) (le_add_right _ k)
  have even := dvd_congr_left (pw_one two) (dvd_trans_all (Common.pw_dvd_of_le two hn) wide)
  refine DyadicOrder.dvd_square_return p D j k _ (HalfPeriodBit.odd_of_unit even cop) minus plus wide ?_
  have pos := Common.pos_of_one_le hD
  have pair := opposite p D hD
  have hit := Order.order_cong (opposite_unit cop pair) pos
  refine (Order.pw_rem_congr pos (rem_square_of_dvd_add pair) (order p D)).eqTrans ?_
  exact (rem_of_eq (pw_mul_bases _ _ _)).eqTrans
    ((Division.rem_mul_congr_all hit hit).eqTrans (rem_of_eq (one_mul one)))

#print axioms dyadic_dvd

end OppositeOrder

end LeanProofs.IPRA.AnalyticNumberTheory
