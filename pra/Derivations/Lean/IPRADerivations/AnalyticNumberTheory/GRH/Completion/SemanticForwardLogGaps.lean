import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticForwardProgram
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From binary-logarithm gaps of the compiled product to natural-logarithm gaps

`logProduct m x` is the natural logarithm of the compiled prime product `A_m(x)` of the arithmetic
sentence `RiemannIPRA.GRH`. This module proves, as statements about real numbers:

* `productValue_pos`: the compiled product is positive;
* `logProduct_eq`: `log A_m(x)` is the sum, over the primes `p ≤ x` and the layers `j + 1` with
  `p ^ (j + 1) ≤ x`, of `layerExponent m p (j + 1) * log p`;
* `log2_bounds`: `log2 a * log 2 ≤ log a < (log2 a + 1) * log 2` for a positive natural `a`;
* `log_gap_bound`: if the literal sentence is true in the standard natural numbers, then for
  `1 ≤ m` and `100 ≤ n`

      |log A_m(2n) - 2 log A_m(n)| ≤ log 2 * (√n * (4000 (m + 1)^4 (1 + log2 (2n))^2) + 2).

The summand `2` pays for the two floors of binary logarithms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardLogGaps

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.Discrete (delta)
open SemanticForwardProgram
open Finset

private theorem inner_pos (m x p : ℕ) (hp : p.Prime) :
    0 < ∏ j ∈ range (Nat.log2 x), (if p ^ (j + 1) ≤ x then p ^ layerExponent m p (j + 1) else 1) :=
  Finset.prod_pos fun _ _ => by split_ifs <;> [exact pow_pos hp.pos _; exact Nat.one_pos]

/-- The compiled prime product `A_m(x)` is positive. -/
theorem productValue_pos (m x : ℕ) : 0 < productValue m x := by
  rw [productValue_eq]
  exact Finset.prod_pos fun p _ => by split_ifs with hp <;> [exact inner_pos m x p hp; exact Nat.one_pos]

/-- The natural logarithm of the compiled prime product `A_m(x)`. -/
noncomputable def logProduct (m x : ℕ) : ℝ := Real.log (productValue m x)

/-- `log A_m(x)` as a sum over the primes `p ≤ x` and the layers `j + 1` with `p ^ (j + 1) ≤ x`. -/
theorem logProduct_eq (m x : ℕ) :
    logProduct m x = ∑ p ∈ range (x + 1), if p.Prime then
      ∑ j ∈ range (Nat.log2 x),
        (if p ^ (j + 1) ≤ x then (layerExponent m p (j + 1) : ℝ) * Real.log p else 0) else 0 := by
  rw [logProduct, productValue_eq, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rw [Nat.cast_prod, Real.log_prod]
      · exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [Nat.cast_pow, Real.log_pow]
      · exact fun _ _ => Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 <| by
          split_ifs <;> [exact pow_pos hp.pos _; exact Nat.one_pos])
    · simp
  · exact fun p _ => Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 <| by
      split_ifs with hp <;> [exact inner_pos m x p hp; exact Nat.one_pos])

/-- The floor binary logarithm of a positive natural number `a` brackets its natural logarithm:
`log2 a * log 2 ≤ log a < (log2 a + 1) * log 2`. -/
theorem log2_bounds {a : ℕ} (ha : 0 < a) :
    (Nat.log2 a : ℝ) * Real.log 2 ≤ Real.log a ∧
      Real.log a < ((Nat.log2 a : ℝ) + 1) * Real.log 2 := by
  rw [Nat.log2_eq_log_two]
  refine ⟨?_, ?_⟩
  · simpa [Real.log_pow] using Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 ha.ne' : (2 : ℝ) ^ Nat.log 2 a ≤ a)
  · simpa [Real.log_pow, Nat.cast_add, Nat.cast_one] using Real.log_lt_log (Nat.cast_pos.2 ha)
      (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a :
        (a : ℝ) < (2 : ℝ) ^ (Nat.log 2 a + 1))

/-- If the literal sentence `RiemannIPRA.GRH` is true in the standard natural numbers, then for every
degree `1 ≤ m` and cutoff `100 ≤ n` the natural logarithms of the compiled product satisfy

    |log A_m(2n) - 2 log A_m(n)| ≤ log 2 * (√n * (4000 (m + 1)^4 (1 + log2 (2n))^2) + 2). -/
theorem log_gap_bound (h : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 100 ≤ n) :
    |logProduct m (2 * n) - 2 * logProduct m n| ≤
      Real.log 2 * (√(n : ℝ) * (4000 * ((m : ℝ) + 1) ^ 4 * (1 + (Nat.log2 (2 * n) : ℝ)) ^ 2) + 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 100 := ⟨n - 100, by omega⟩
  set L₂ := Nat.log2 (productValue (d + 1) (2 * (t + 100)))
  set L₁ := Nat.log2 (productValue (d + 1) (t + 100))
  set D := delta L₂ (2 * L₁)
  set B : ℕ := 4000 * (d + 1 + 1) ^ 4 * (1 + Nat.log2 (2 * (t + 100))) ^ 2
  -- the natural-number distance bounds the real distance
  have hD₁ : (L₂ : ℝ) ≤ 2 * L₁ + D := by exact_mod_cast (by unfold D delta; omega : L₂ ≤ 2 * L₁ + D)
  have hD₂ : (2 : ℝ) * L₁ ≤ L₂ + D := by exact_mod_cast (by unfold D delta; omega : 2 * L₁ ≤ L₂ + D)
  -- the square bound gives the bound by the square root
  have hDle : (D : ℝ) ≤ √((t + 100 : ℕ) : ℝ) *
      (4000 * (((d + 1 : ℕ) : ℝ) + 1) ^ 4 * (1 + (Nat.log2 (2 * (t + 100)) : ℝ)) ^ 2) := by
    have h1 := Real.le_sqrt_of_sq_le (by exact_mod_cast literal_gap_bound h d t :
      (D : ℝ) ^ 2 ≤ ((t + 100 : ℕ) : ℝ) * (B : ℝ) ^ 2)
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at h1
    exact h1.trans_eq (by unfold B; push_cast; ring)
  -- the two binary logarithms
  obtain ⟨b₂l, b₂u⟩ := log2_bounds (productValue_pos (d + 1) (2 * (t + 100)))
  obtain ⟨b₁l, b₁u⟩ := log2_bounds (productValue_pos (d + 1) (t + 100))
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have key : |logProduct (d + 1) (2 * (t + 100)) - 2 * logProduct (d + 1) (t + 100)| ≤
      Real.log 2 * ((D : ℝ) + 2) := by
    rw [logProduct, logProduct, abs_le]; constructor <;> nlinarith
  exact key.trans (by gcongr)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardLogGaps
