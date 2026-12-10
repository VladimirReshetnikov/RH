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
  simp [coeff, weight]

/-- The summatory function of the complex coefficients is the character-product Chebyshev sum. -/
theorem sum_coeff (m K : ℕ) : ∑ n ∈ Icc 1 K, coeff m n = ((chebyshev m K : ℝ) : ℂ) := by
  simp [chebyshev, Complex.ofReal_sum, coeff_eq_weight]

/-- If the literal sentence `RiemannIPRA.GRH` is true in the standard natural numbers, then for every
`1 ≤ m` and every `r > 1/2` the dyadic gaps of the summatory function of `gcd(m, n - 1) * Λ(n)` are
`O(K^r)`. -/
theorem dyadic_isBigO (h : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 1 / 2 < r) :
    (fun K : ℕ => ∑ n ∈ Icc 1 K, coeff m n - 2 * ∑ n ∈ Icc 1 (K / 2), coeff m n) =O[atTop]
      fun K : ℕ => (K : ℝ) ^ r := by
  set ε : ℝ := (r - 1 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  refine IsBigO.of_bound (40000 * ((m : ℝ) + 1) ^ 4 / ε ^ 2) ?_
  filter_upwards [eventually_ge_atTop 200] with K hK
  rw [sum_coeff, sum_coeff, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) r)]
  refine (dyadic_gap_bound h hm hK).trans ?_
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hlog : Real.log K ≤ (K : ℝ) ^ ε / ε := Real.log_le_rpow_div hKpos.le hε0
  have hlog0 : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  have hpow : √(K : ℝ) * ((K : ℝ) ^ ε / ε) ^ 2 = (K : ℝ) ^ r / ε ^ 2 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hKpos.le, ← mul_div_assoc,
      Real.sqrt_eq_rpow, ← Real.rpow_add hKpos]
    congr 2; push_cast; rw [hε]; ring
  calc 40000 * ((m : ℝ) + 1) ^ 4 * √(K : ℝ) * Real.log K ^ 2
      ≤ 40000 * ((m : ℝ) + 1) ^ 4 * √(K : ℝ) * ((K : ℝ) ^ ε / ε) ^ 2 := by gcongr
    _ = 40000 * ((m : ℝ) + 1) ^ 4 / ε ^ 2 * (K : ℝ) ^ r := by rw [_root_.mul_assoc, hpow]; ring

/-- **The open right half of the critical strip.** If the literal sentence `RiemannIPRA.GRH` is true in
the standard natural numbers, then for every modulus `N ≥ 1` and every Dirichlet character `χ` modulo
`N`, primitive or not, `L(s, χ) ≠ 0` for `1/2 < re s < 1`. -/
theorem LFunction_ne_zero_of_literal_grh_of_re_lt_one
    (h : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (h1 : 1 / 2 < s.re) (h2 : s.re < 1) :
    LFunction χ s ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  exact LFunction_ne_zero_of_dyadic_isBigO (by omega : 1 ≤ k + 1)
    (fun r hr => dyadic_isBigO h (by omega) hr)
    (Nat.add_sub_cancel k 1 ▸ pred_mem_divisorIndex (by omega : 1 ≤ k + 1)) χ h1 h2

/-- **The half plane.** If the literal sentence `RiemannIPRA.GRH` is true in the standard natural
numbers, then for every modulus `N ≥ 1`, every Dirichlet character `χ` modulo `N` and every `s` with
`1/2 < re s`, `L(s, χ) ≠ 0`, except at the pole `s = 1` of the principal character. -/
theorem LFunction_ne_zero_of_literal_grh (h : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) (N : ℕ)
    [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) (hpole : χ ≠ 1 ∨ s ≠ 1) :
    LFunction χ s ≠ 0 :=
  (lt_or_ge s.re 1).elim (LFunction_ne_zero_of_literal_grh_of_re_lt_one h N χ hs)
    (LFunction_ne_zero_of_one_le_re χ hpole)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardCharacters
