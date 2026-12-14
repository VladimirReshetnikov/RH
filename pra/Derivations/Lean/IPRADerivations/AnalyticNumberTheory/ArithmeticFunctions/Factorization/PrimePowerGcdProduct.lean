import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerReserve
import IPRADerivations.DiophantineNumberTheory.LinearCongruenceSolver

/-! # A precision bound for the product of two arbitrary scalars

First replace a common multiplier by its gcd with the modulus.
For a prime power q and c t < q, both gcds together divide q. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos rem_mul_right_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence (solve solve_of_divisible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gcd_scaled_congruence {t x y q : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] le one t)
    (eq : Γ ⊢[PRAAx] rem (t*x) q ≐ rem (t*y) q) :
    Γ ⊢[PRAAx] rem (gcd t q*x) q ≐ rem (gcd t q*y) q := by
  let z := solve q t (gcd t q)
  have pos := Common.pos_of_one_le hq
  have div := dvd_self' (gcd_pos (B := q) (Common.pos_of_one_le ht))
  have sol := solve_of_divisible q t (gcd t q) hq ht div
  have act (a : PTm n) : Γ ⊢[PRAAx] rem (t*a*z) q ≐ rem (gcd t q*a) q := by
    refine Prf.eqTrans ?_ (rem_mul_right_congr a pos sol)
    exact congrAp2 remF (by unfold z; ipra_ring) (.eqRefl _)
  exact (act x).eqSymm.eqTrans ((rem_mul_right_congr z pos eq).eqTrans (act y))

theorem gcd_product_reserve (p k c t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (ht : Γ ⊢[PRAAx] le one t)
    (small : Γ ⊢[PRAAx] lt (c*t) (pw p k)) :
    let q := pw p k
    Γ ⊢[PRAAx] dvd (gcd c q * gcd t q) q := by
  let q := pw p k
  have pc := Common.pos_of_one_le hc
  have pt := Common.pos_of_one_le ht
  have gc := gcd_pos (B := q) pc
  have gt := gcd_pos (B := q) pt
  have dc := gcd_dvd' (b := q) pc
  have dt := gcd_dvd' (b := q) pt
  have pos := Common.one_le_mul _ _ (Common.one_le_of_pos gc) (Common.one_le_of_pos gt)
  have bound := Common.mul_le_mul (dvd_le' gc dc.andE₁ pc) (dvd_le' gt dt.andE₁ pt)
  refine small_power_divisor p k k _ hp pos (lt_of_lt_of_le (lt_of_le_of_lt bound small)
    (pw_le_pw_exp (le_trans Common.one_le_two hp.andE₁) (le_succ_self _))) ?_
  refine dvd_of_eq' (Common.pos_of_one_le pos) (w := quo q (gcd c q)*quo q (gcd t q)) ?_
  refine (pw_add _ _ _).eqTrans ((congrMul (eq_of_dvd' gc dc.andE₂)
    (eq_of_dvd' gt dt.andE₂)).eqTrans ?_)
  ipra_ring

#print axioms gcd_scaled_congruence
#print axioms gcd_product_reserve

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation
