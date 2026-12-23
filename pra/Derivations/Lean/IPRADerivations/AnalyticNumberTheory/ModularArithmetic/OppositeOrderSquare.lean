import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportOrbit

/-! # A square norm for the order of −p

When a power of two divides D but misses p+1, no odd power of p
can give −1 modulo D. This uses just the width of the dyadic marks.
The resulting even order f gives a square p^f with D dividing p^f−1. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.OppositeOrder

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open ModularArithmetic (negative_even_power)
open OddPowerPeriod (width)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D k : PTm n}

theorem dyadic_even (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two k) D) :
    Γ ⊢[PRAAx] dvd two (order p D) := by
  let i := half (order p D)
  have div := OddPowerPeriod.divides p D k small large
  have even := dvd_trans_all (dvd_mul_all (width p) (dvd_refl two)) div
  have miss := (OddPowerPeriod.at_odd_power p i (HalfPeriodBit.odd_of_unit even cop)).andE₂
  have hit := (hit_iff p D i hD cop).andE₂
  ipra_cases (even_or_odd (order p D)) as [ev,od] with [div,miss,hit]
  · exact dvd_of_multiple ev
  · have ret := dvd_congr (od.eqTrans (succ_eq_add_one _).eqSymm) (dvd_refl _)
    exact .botE _ (miss.impE (dvd_trans_all div (hit.impE ret)))

theorem square_norm (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (even : Γ ⊢[PRAAx] dvd two (order p D)) :
    let b := quo (order p D) two
    Γ ⊢[PRAAx] (pw p (order p D) ≐ pw p b*pw p b) ⋏ le (two*b) (phi D) := by
  intro b
  have split := factor_of_dvd even
  have limit := (Order.mu_found (opposite_unit cop (opposite p D hD)) (Common.pos_of_one_le hD)).andE₁
  exact .andI ((congrAp2 powF split (.eqRefl p)).eqTrans (Common.pw_double p b))
    (le_congr split (.eqRefl _) limit)

theorem dvd_norm_sub_one (hp : Γ ⊢[PRAAx] le one p) (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (even : Γ ⊢[PRAAx] dvd two (order p D)) :
    Γ ⊢[PRAAx] dvd D (monus (pw p (order p D)) one) := by
  have pos := Common.pos_of_one_le hD
  have split := factor_of_dvd even
  have ret := Order.order_cong (opposite_unit cop (opposite p D hD)) pos
  have same := negative_even_power p D (quo (order p D) two) hD
  have gap := eq_add_of_le (pw_one_le hp (order p D))
  refine (rem_of_balanced_add pos ((add_comm _ _).eqTrans gap.eqSymm) (zero_add one)
    (.eqRefl _) ?_).eqTrans (rem_zero _)
  exact (rem_of_eq (congrAp2 powF split (.eqRefl p))).eqTrans (same.eqSymm.eqTrans
    ((rem_of_eq (congrAp2 powF split.eqSymm (.eqRefl _))).eqTrans ret))

#print axioms dyadic_even
#print axioms square_norm
#print axioms dvd_norm_sub_one

end LeanProofs.IPRA.AnalyticNumberTheory.OppositeOrder
