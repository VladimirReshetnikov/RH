import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticForwardChebyshev
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticForwardMellin

/-!
# From the arithmetic sentence to every Dirichlet character

This module composes the arithmetic reading of the literal sentence `RiemannIPRA.GRH` with the analytic
exclusion of zeros. It imports no proof of GRH and not the converse interpretation.

* `dyadic_isBigO`: if the literal sentence is true in the standard natural numbers, then for every
  `1 ≤ m` and every `r > 1/2` the dyadic gaps `A(K) - 2 A(K / 2)` of the summatory function `A` of
  `gcd(m, n - 1) * Λ(n)` are `O(K^r)` (from `SemanticForwardChebyshev.dyadic_gap_bound`).
* `LFunction_ne_zero_of_literal_grh_of_re_lt_one`: hence, for every modulus `N ≥ 1` and every Dirichlet
  character `χ` modulo `N`, primitive or not, `L(s, χ) ≠ 0` for `1/2 < re s < 1`. The modulus `N`
  itself is a divisor of `m = N`, so no reduction to primitive characters is needed.
* `LFunction_ne_zero_of_literal_grh`: together with Mathlib's nonvanishing on `1 ≤ re s`
  (`DirichletCharacter.LFunction_ne_zero_of_one_le_re`), `L(s, χ) ≠ 0` for `1/2 < re s`, except at the
  pole `s = 1` of the principal character.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardCharacters

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open Finset Filter Asymptotics
open DirichletCharacter
open SemanticForwardChebyshev SemanticForwardDirichlet SemanticForwardMellin

/-- The complex coefficient of `SemanticForwardDirichlet` is the real weight of
`SemanticForwardChebyshev`. -/
theorem coeff_eq_weight (m n : ℕ) : coeff m n = ((weight m n : ℝ) : ℂ) := by
  unfold coeff weight
  push_cast
  rfl

/-- The summatory function of the complex coefficients is the character-product Chebyshev sum. -/
theorem sum_coeff (m K : ℕ) : ∑ n ∈ Icc 1 K, coeff m n = ((chebyshev m K : ℝ) : ℂ) := by
  unfold chebyshev
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun n _ => coeff_eq_weight m n

/-- If the literal sentence `RiemannIPRA.GRH` is true in the standard natural numbers, then for every
`1 ≤ m` and every `r > 1/2` the dyadic gaps of the summatory function of `gcd(m, n - 1) * Λ(n)` are
`O(K^r)`. -/
theorem dyadic_isBigO (h : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 1 / 2 < r) :
    (fun K : ℕ => ∑ n ∈ Icc 1 K, coeff m n - 2 * ∑ n ∈ Icc 1 (K / 2), coeff m n) =O[atTop]
      fun K : ℕ => (K : ℝ) ^ r := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (r - 1 / 2) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  refine IsBigO.of_bound (40000 * ((m : ℝ) + 1) ^ 4 / ε ^ 2) ?_
  filter_upwards [eventually_ge_atTop 200] with K hK
  have hcast : ((chebyshev m K : ℝ) : ℂ) - 2 * ((chebyshev m (K / 2) : ℝ) : ℂ) =
      ((chebyshev m K - 2 * chebyshev m (K / 2) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [sum_coeff, sum_coeff, hcast, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) r)]
  refine (dyadic_gap_bound h hm hK).trans ?_
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hlog0 : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  have hlog : Real.log K ≤ (K : ℝ) ^ ε / ε := Real.log_le_rpow_div hKpos.le hε0
  have hsq : Real.log K ^ 2 ≤ ((K : ℝ) ^ ε / ε) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
  have e1 : ((K : ℝ) ^ ε) ^ 2 = (K : ℝ) ^ (2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hKpos.le]
    congr 1
    push_cast
    ring
  have e2 : √(K : ℝ) * (K : ℝ) ^ (2 * ε) = (K : ℝ) ^ r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hKpos]
    congr 1
    rw [hε]
    ring
  have hpow : √(K : ℝ) * ((K : ℝ) ^ ε / ε) ^ 2 = (K : ℝ) ^ r / ε ^ 2 := by
    rw [div_pow, e1, ← mul_div_assoc, e2]
  calc 40000 * ((m : ℝ) + 1) ^ 4 * √(K : ℝ) * Real.log K ^ 2
      ≤ 40000 * ((m : ℝ) + 1) ^ 4 * √(K : ℝ) * ((K : ℝ) ^ ε / ε) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 40000 * ((m : ℝ) + 1) ^ 4 * (√(K : ℝ) * ((K : ℝ) ^ ε / ε) ^ 2) := by ring
    _ = 40000 * ((m : ℝ) + 1) ^ 4 / ε ^ 2 * (K : ℝ) ^ r := by rw [hpow]; ring

/-- **The open right half of the critical strip.** If the literal sentence `RiemannIPRA.GRH` is true in
the standard natural numbers, then for every modulus `N ≥ 1` and every Dirichlet character `χ` modulo
`N`, primitive or not, `L(s, χ) ≠ 0` for `1/2 < re s < 1`. -/
theorem LFunction_ne_zero_of_literal_grh_of_re_lt_one
    (h : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (h1 : 1 / 2 < s.re) (h2 : s.re < 1) :
    LFunction χ s ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  have hm : 1 ≤ k + 1 := by omega
  have hk : k ∈ divisorIndex (k + 1) := by
    simpa using pred_mem_divisorIndex hm
  exact LFunction_ne_zero_of_dyadic_isBigO hm (fun r hr => dyadic_isBigO h hm hr) hk χ h1 h2

/-- **The half plane.** If the literal sentence `RiemannIPRA.GRH` is true in the standard natural
numbers, then for every modulus `N ≥ 1`, every Dirichlet character `χ` modulo `N` and every `s` with
`1/2 < re s`, `L(s, χ) ≠ 0`, except at the pole `s = 1` of the principal character. -/
theorem LFunction_ne_zero_of_literal_grh (h : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) (N : ℕ)
    [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) (hpole : χ ≠ 1 ∨ s ≠ 1) :
    LFunction χ s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h1 | h1
  · exact LFunction_ne_zero_of_literal_grh_of_re_lt_one h N χ hs h1
  · exact LFunction_ne_zero_of_one_le_re χ hpole h1

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardCharacters
