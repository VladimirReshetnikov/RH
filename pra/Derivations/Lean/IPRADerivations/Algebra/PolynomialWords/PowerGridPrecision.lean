import IPRADerivations.Algebra.PolynomialWords.PowerGrid
import IPRADerivations.Combinatorics.KummerDigits

/-!
# Precision for polynomial substitution

Write `T(J) = J(J−1)/2`. For a polynomial of degree `d < J` and a prime
`p`, the valuation of `d!` and the degree together cost at most `1 + T(J)`
digits. A width of `d + W` also permits a second coefficient comparison
of width `W` at precision `d`. In both estimates `D` digits remain
available for denominators.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Combinatorics.KummerDigits (val_fact_le)
open LeanProofs.IPRA.Foundations.TriangleWeights
  (tri tri_mono tri_add le_succ_tri double_le_succ_tri)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem triangular_guard_room (D H J : PTm n) :
    Γ ⊢[PRAAx] le (D + succ (tri J)) (H + depth (succ H + D) J zero) := by
  ipra_rw [depth_zero]
  ipra_le 2 * 𝔞 H

/-- Legendre's formula bounds the valuation of `d!` by `d`. The strict
width bound gives `2d ≤ 1 + tri J`, so both terms fit. -/
theorem factorial_degree_room (p d D H J : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] lt d J) :
    Γ ⊢[PRAAx] le (D + val p (fact d) + d) (H + depth (succ H + D) J zero) := by
  have cost := le_trans (add_le_add_right d (val_fact_le p d hp))
    (le_trans (double_le_succ_tri d) (Order.succ_le_succ (tri_mono hd)))
  exact le_trans (le_congr (add_assoc _ _ _).eqSymm (.eqRefl _) (add_le_add_left D cost))
    (triangular_guard_room D H J)

theorem factorial_room (p d D H J : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le d J) :
    Γ ⊢[PRAAx] le (D + val p (fact d))
      (succ (H + depth (succ H + D) J zero)) :=
  le_trans (add_le_add_left D (le_trans (val_fact_le p d hp) (le_trans hd (le_succ_tri J))))
    (le_trans (triangular_guard_room D H J) (le_succ_self _))

/-- Since `d ≤ 1 + tri d`, the input width `d + W` covers the
output precision while preserving the entire denominator guard. -/
theorem additive_output_precision (H D d W J : PTm n) (h : Γ ⊢[PRAAx] le (d + W) J) :
    Γ ⊢[PRAAx] le (D + depth d W zero) (H + depth (succ H + D) J zero) := by
  refine le_trans (add_le_add_left D ?_) (triangular_guard_room D H J)
  refine le_trans ?_ (Order.succ_le_succ (tri_mono h))
  ipra_rw [depth_zero, tri_add]
  ipra_le sl (le_succ_tri (Γ := Γ) d) + 𝔞 d * 𝔞 W

theorem output_precision (H D d W J : PTm n) (h : Γ ⊢[PRAAx] le (d + succ W) J) :
    Γ ⊢[PRAAx] le (depth d W zero) (H + depth (succ H + D) J zero) :=
  le_trans (le_add_left _ D) (additive_output_precision H D d W J
    (le_trans (add_le_add_left d (le_succ_self W)) h))

#print axioms factorial_degree_room
#print axioms factorial_room
#print axioms additive_output_precision

end LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid
