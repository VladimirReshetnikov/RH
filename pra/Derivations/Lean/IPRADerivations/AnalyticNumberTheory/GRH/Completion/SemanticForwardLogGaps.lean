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
    0 < ∏ j ∈ range (Nat.log2 x), (if p ^ (j + 1) ≤ x then p ^ layerExponent m p (j + 1) else 1) := by
  refine Finset.prod_pos fun j _ => ?_
  split_ifs
  · exact pow_pos hp.pos _
  · exact Nat.one_pos

/-- The compiled prime product `A_m(x)` is positive. -/
theorem productValue_pos (m x : ℕ) : 0 < productValue m x := by
  rw [productValue_eq]
  refine Finset.prod_pos fun p _ => ?_
  split_ifs with hp
  · exact inner_pos m x p hp
  · exact Nat.one_pos

/-- The natural logarithm of the compiled prime product `A_m(x)`. -/
noncomputable def logProduct (m x : ℕ) : ℝ := Real.log (productValue m x)

/-- `log A_m(x)` as a sum over the primes `p ≤ x` and the layers `j + 1` with `p ^ (j + 1) ≤ x`. -/
theorem logProduct_eq (m x : ℕ) :
    logProduct m x = ∑ p ∈ range (x + 1), if p.Prime then
      ∑ j ∈ range (Nat.log2 x),
        (if p ^ (j + 1) ≤ x then (layerExponent m p (j + 1) : ℝ) * Real.log p else 0) else 0 := by
  unfold logProduct
  rw [productValue_eq, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · simp only [if_pos hp]
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : p ^ (j + 1) ≤ x
        · simp only [if_pos hj]
          rw [Nat.cast_pow, Real.log_pow]
        · simp only [if_neg hj, Nat.cast_one, Real.log_one]
      · intro j _
        refine Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 ?_)
        split_ifs
        · exact pow_pos hp.pos _
        · exact Nat.one_pos
    · simp only [if_neg hp, Nat.cast_one, Real.log_one]
  · intro p _
    refine Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 ?_)
    split_ifs with hp
    · exact inner_pos m x p hp
    · exact Nat.one_pos

/-- The floor binary logarithm of a positive natural number `a` brackets its natural logarithm:
`log2 a * log 2 ≤ log a < (log2 a + 1) * log 2`. -/
theorem log2_bounds {a : ℕ} (ha : 0 < a) :
    (Nat.log2 a : ℝ) * Real.log 2 ≤ Real.log a ∧
      Real.log a < ((Nat.log2 a : ℝ) + 1) * Real.log 2 := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.2 ha
  rw [Nat.log2_eq_log_two]
  constructor
  · have h : (2 : ℝ) ^ Nat.log 2 a ≤ a := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 ha)
    have h' := Real.log_le_log (by positivity) h
    rwa [Real.log_pow] at h'
  · have h : (a : ℝ) < (2 : ℝ) ^ (Nat.log 2 a + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
    have h' := Real.log_lt_log ha' h
    rw [Real.log_pow] at h'
    push_cast at h'
    exact h'

/-- If the literal sentence `RiemannIPRA.GRH` is true in the standard natural numbers, then for every
degree `1 ≤ m` and cutoff `100 ≤ n` the natural logarithms of the compiled product satisfy

    |log A_m(2n) - 2 log A_m(n)| ≤ log 2 * (√n * (4000 (m + 1)^4 (1 + log2 (2n))^2) + 2). -/
theorem log_gap_bound (h : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 100 ≤ n) :
    |logProduct m (2 * n) - 2 * logProduct m n| ≤
      Real.log 2 * (√(n : ℝ) * (4000 * ((m : ℝ) + 1) ^ 4 * (1 + (Nat.log2 (2 * n) : ℝ)) ^ 2) + 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 100 := ⟨n - 100, by omega⟩
  have hlit := literal_gap_bound h d t
  set L₂ := Nat.log2 (productValue (d + 1) (2 * (t + 100))) with hL₂
  set L₁ := Nat.log2 (productValue (d + 1) (t + 100)) with hL₁
  set D := delta L₂ (2 * L₁) with hD
  set B : ℕ := 4000 * (d + 1 + 1) ^ 4 * (1 + Nat.log2 (2 * (t + 100))) ^ 2 with hB
  -- the natural-number distance bounds the real distance
  have hD₁ : L₂ ≤ 2 * L₁ + D := by rw [hD]; unfold delta; omega
  have hD₂ : 2 * L₁ ≤ L₂ + D := by rw [hD]; unfold delta; omega
  have hD₁' : (L₂ : ℝ) ≤ 2 * L₁ + D := by exact_mod_cast hD₁
  have hD₂' : (2 : ℝ) * L₁ ≤ L₂ + D := by exact_mod_cast hD₂
  -- the square bound gives the bound by the square root
  have hsq : (D : ℝ) ^ 2 ≤ ((t + 100 : ℕ) : ℝ) * (B : ℝ) ^ 2 := by exact_mod_cast hlit
  have hDle : (D : ℝ) ≤ √((t + 100 : ℕ) : ℝ) * B := by
    have h1 : (D : ℝ) ≤ √(((t + 100 : ℕ) : ℝ) * (B : ℝ) ^ 2) := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at h1
  have hBcast : (B : ℝ) = 4000 * (((d + 1 : ℕ) : ℝ) + 1) ^ 4 *
      (1 + (Nat.log2 (2 * (t + 100)) : ℝ)) ^ 2 := by
    rw [hB]; push_cast; ring
  rw [hBcast] at hDle
  -- the two binary logarithms
  have b₂ := log2_bounds (productValue_pos (d + 1) (2 * (t + 100)))
  have b₁ := log2_bounds (productValue_pos (d + 1) (t + 100))
  rw [← hL₂] at b₂
  rw [← hL₁] at b₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e₁ := mul_le_mul_of_nonneg_right hD₁' hlog2.le
  have e₂ := mul_le_mul_of_nonneg_right hD₂' hlog2.le
  unfold logProduct
  obtain ⟨b₂l, b₂u⟩ := b₂
  obtain ⟨b₁l, b₁u⟩ := b₁
  generalize Real.log (productValue (d + 1) (2 * (t + 100))) = S₂ at b₂l b₂u ⊢
  generalize Real.log (productValue (d + 1) (t + 100)) = S₁ at b₁l b₁u ⊢
  generalize (L₂ : ℝ) = l₂ at b₂l b₂u e₁ e₂
  generalize (L₁ : ℝ) = l₁ at b₁l b₁u e₁ e₂
  generalize (D : ℝ) = δ at e₁ e₂ hDle
  generalize Real.log 2 = c at hlog2 b₂l b₂u b₁l b₁u e₁ e₂ ⊢
  have key : |S₂ - 2 * S₁| ≤ c * (δ + 2) := by
    rw [abs_le]
    constructor <;> linarith
  refine key.trans ?_
  gcongr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardLogGaps
