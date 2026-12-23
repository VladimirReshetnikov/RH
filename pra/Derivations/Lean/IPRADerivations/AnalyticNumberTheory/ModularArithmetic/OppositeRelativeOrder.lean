import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.HalfPeriodBit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeOrder
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Foundations.ShortExponent

/-! # Relative orders of minus a unit

For q dividing D, write o and O for the orders of −p modulo q and D.
Steps of length o have exact period O/o modulo D. If an odd power of p
hits −1 modulo q then o is odd, so every power of two dividing O still
divides O/o. A short hit also bounds o by the first covering exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left pos_of_eq_mul)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.Foundations.LeastExponent (leastExponent short_exponent_le)
open ModularArithmetic (negativePower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Order

/-- Stepping by any divisor of the period gives exactly the quotient period.
This also covers a zero representative of the unit modulo one. -/
theorem ord_pow_of_dvd {a D d : PTm n} (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (pos : Γ ⊢[PRAAx] D ≐ succ (pred D)) (div : Γ ⊢[PRAAx] dvd d (ord a D)) :
    Γ ⊢[PRAAx] ord (pw a d) D ≐ quo (ord a D) d := by
  have unit := coprime_pow_left cop d
  have fac := factor_of_dvd div
  have hO : Γ ⊢[PRAAx] ord a D ≐ succ (pred (ord a D)) := Common.succ_pos _
  have hd := pos_of_eq_mul hO (fac.eqTrans (mul_comm _ _))
  refine dvd_antisymm (order_dvd_of_pow unit pos ?_) ?_
  · exact (rem_of_eq ((pw_pow a d _).eqTrans (congrPw (.eqRefl a) fac.eqSymm))).eqTrans
      (order_cong cop pos)
  · have ret := order_dvd_of_pow cop pos
      ((rem_of_eq (pw_pow a d (ord (pw a d) D)).eqSymm).eqTrans (order_cong unit pos))
    exact dvd_of_multiple (Common.mul_cancel_eq hd ((factor_of_dvd ret).eqTrans
      ((congrMul fac (.eqRefl _)).eqTrans (mul_assoc _ _ _))))

#print axioms ord_pow_of_dvd

end Order

/-- Removing an odd factor preserves every dyadic divisor. -/
theorem DyadicOrder.dvd_quo_of_odd {d O k : PTm n} (div : Γ ⊢[PRAAx] dvd d O)
    (odd : Γ ⊢[PRAAx] rem d two ≐ one) (wide : Γ ⊢[PRAAx] dvd (pw two k) O) :
    Γ ⊢[PRAAx] dvd (pw two k) (quo O d) :=
  Gcd.gauss (coprime_pow_left (Gcd.coprime_symm (Gcd.coprime_of_rem_one odd)) k)
    (dvd_congr (factor_of_dvd div) wide)

#print axioms DyadicOrder.dvd_quo_of_odd

namespace OppositeOrder

variable {p q D j k L : PTm n}

/-- Both representatives of −p agree modulo the smaller modulus. -/
theorem rem_opposite_of_dvd (p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hD : Γ ⊢[PRAAx] le one D) (div : Γ ⊢[PRAAx] dvd q D) :
    Γ ⊢[PRAAx] rem (negativePower p q one) q ≐ rem (negativePower p D one) q :=
  rem_of_balanced_add (Common.pos_of_one_le hq) (add_comm _ _) (add_comm _ _) (.eqRefl _)
    ((opposite p q hq).eqTrans (dvd_trans_all div (opposite p D hD)).eqSymm)

theorem dvd_of_modulus_dvd (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (div : Γ ⊢[PRAAx] dvd q D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one) :
    Γ ⊢[PRAAx] dvd (order p q) (order p D) := by
  have pos := Common.pos_of_one_le hq
  have unit := opposite_unit (Gcd.coprime_divisors cop (dvd_refl p) div) (opposite p q hq)
  have ret := Order.order_cong (opposite_unit cop (opposite p D hD)) (Common.pos_of_one_le hD)
  exact Order.order_dvd_of_pow unit pos
    ((Order.pw_rem_congr pos (rem_opposite_of_dvd p hq hD div) (order p D)).eqTrans
      (rem_congr_of_dvd div ret))

theorem relative_period (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (div : Γ ⊢[PRAAx] dvd q D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one) :
    Γ ⊢[PRAAx] Order.ord (pw (negativePower p D one) (order p q)) D ≐
      quo (order p D) (order p q) :=
  Order.ord_pow_of_dvd (opposite_unit cop (opposite p D hD)) (Common.pos_of_one_le hD)
    (dvd_of_modulus_dvd hq hD div cop)

theorem dvd_of_hit (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd p q ≐ one)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*j))+one)) :
    Γ ⊢[PRAAx] dvd (order p q) (succ (two*j)) :=
  (hit_iff p q j hq cop).andE₁.impE hit

theorem odd_of_hit (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd p q ≐ one)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*j))+one)) :
    Γ ⊢[PRAAx] rem (order p q) two ≐ one :=
  HalfPeriodBit.odd_of_unit (dvd_refl two) (Gcd.coprime_divisors
    (Gcd.coprime_of_one_add_mul ((succ_eq_add_one (two*j)).eqTrans (add_comm _ _)))
    (dvd_of_hit hq cop hit) (dvd_refl two))

theorem le_least_of_short_hit (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le one q)
    (cop : Γ ⊢[PRAAx] gcd p q ≐ one) (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*j))+one))
    (short : Γ ⊢[PRAAx] lt (pw p (two*j)) L) :
    Γ ⊢[PRAAx] le (order p q) (leastExponent p L) :=
  le_trans (dvd_le_of_pos (dvd_of_hit hq cop hit) (Common.succ_pos _))
    (short_exponent_le hp short)

theorem dyadic_dvd_quotient (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (div : Γ ⊢[PRAAx] dvd q D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*j))+one))
    (wide : Γ ⊢[PRAAx] dvd (pw two k) (order p D)) :
    Γ ⊢[PRAAx] dvd (pw two k) (quo (order p D) (order p q)) :=
  DyadicOrder.dvd_quo_of_odd (dvd_of_modulus_dvd hq hD div cop)
    (odd_of_hit hq (Gcd.coprime_divisors cop (dvd_refl p) div) hit) wide

#print axioms rem_opposite_of_dvd
#print axioms dvd_of_modulus_dvd
#print axioms relative_period
#print axioms dvd_of_hit
#print axioms odd_of_hit
#print axioms le_least_of_short_hit
#print axioms dyadic_dvd_quotient

end OppositeOrder

end LeanProofs.IPRA.AnalyticNumberTheory
