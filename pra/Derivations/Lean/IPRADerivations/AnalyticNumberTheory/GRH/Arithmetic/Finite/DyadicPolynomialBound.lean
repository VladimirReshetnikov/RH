import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RatioEndpoint
import IPRADerivations.Foundations.DyadicGain

/-! An explicit dyadic threshold for a polynomial with an arbitrary
natural exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicPolynomialBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_le_of_succ le_of_pw_two_lt_succ lt_blog_all)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb amplitude_reserve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Beyond this explicit threshold, `2^j` bounds `(A*j)^e` for all
natural coefficients and exponents. -/
def threshold (A e : PTm n) : PTm n := pw two (two*(A+num 4*e))

theorem dominates (A e j : PTm n) (large : Γ ⊢[PRAAx] le (threshold A e) j) :
    Γ ⊢[PRAAx] le (pw (A*j) e) (pw two j) := by
  let k := blog j
  let q := quo k two
  let R := A+num 4*e
  have hj := le_trans (pw_one_le Common.one_le_two (two*R)) large
  have index := le_of_pw_two_lt_succ (lt_of_le_of_lt large (lt_blog_all j))
  have qBound : Γ ⊢[PRAAx] le R q := Division.le_quo_of_mul_le (.eqRefl two) index
  have hA : Γ ⊢[PRAAx] le A q := le_trans (le_add_right A _) qBound
  have hE : Γ ⊢[PRAAx] le (num 4*e) (succ q) := le_trans (le_add_left _ A) (le_trans qBound (le_succ_self q))
  have division := div_mod_at (x := k) (Γ := Γ) (.eqRefl two)
  have remBound := Common.le_of_lt_succ division.andE₂
  have kBound : Γ ⊢[PRAAx] le k (two*q+one) :=
    le_congr division.andE₁.eqSymm (.eqRefl _) (add_le_add_left (two*q) remBound)
  have sum : Γ ⊢[PRAAx] le (A+succ k) (num 4*succ q) := le_trans
    (add_le_add₂ hA (Common.succ_le_succ kBound))
    (le_of_eq_add (d := q+two) (by ipra_ring))
  have prod : Γ ⊢[PRAAx] le ((A+succ k)*e) (succ q*succ q) := le_trans
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right e sum)) (mul_le_mul_right (succ q) hE)
  have logPair : Γ ⊢[PRAAx] le (q+q) k :=
    le_congr (by ipra_ring) (.eqRefl _) (Division.mul_quo_le (x := k) (.eqRefl two))
  have digital := Common.mul_le_mul (amplitude_reserve (Γ := Γ) q) (amplitude_reserve q)
  have exponents : Γ ⊢[PRAAx] le ((A+succ k)*e) j :=
    le_trans prod (le_trans (le_congr (.eqRefl _) (pw_add two q q).eqSymm digital)
      (le_trans (pw_le_pw_exp Common.one_le_two logPair) (blog_le_of_succ (Common.pos_of_one_le hj))))
  have base : Γ ⊢[PRAAx] le (A*j) (pw two (A+succ k)) := le_congr (.eqRefl _) (pw_add two A (succ k)).eqSymm
    (Common.mul_le_mul (amplitude_absorb A) (le_of_lt (lt_blog_all j)))
  exact le_trans (le_congr (.eqRefl _) (pw_pow two (A+succ k) e) (pw_le_pw e base))
    (pw_le_pw_exp Common.one_le_two exponents)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicPolynomialBound
