import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticForwardLogGaps
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Prime.Int

/-!
# The character-product Chebyshev sum and its dyadic gaps

For a modulus `m` put `weight m n = gcd(m, n - 1) * Λ(n)` and `chebyshev m N = ∑_{1 ≤ n ≤ N} weight m n`.
(The module `SemanticForwardDirichlet` shows that `gcd(m, n - 1)` is the sum of `χ(n)` over all
Dirichlet characters `χ` modulo the divisors of `m`, so `chebyshev m` is the summatory function of the
logarithmic derivative of the product of their `L`-functions.)

* `sum_mul_vonMangoldt`: a sum of `f n * Λ n` over `1 ≤ n ≤ N` is a sum over the primes `p ≤ N` and the
  layers `j + 1` with `p ^ (j + 1) ≤ N` of `f (p ^ (j + 1)) * log p`.
* `abs_logProduct_sub_chebyshev_le`: for `1 ≤ m`, the logarithm of the compiled product differs from
  the Chebyshev sum by at most `m * sqrt N * log2 N * log N`. Only the first-layer identity and the
  bound `≤ m` of the compiled exponents are used.
* `dyadic_gap_bound`: if the literal sentence `RiemannIPRA.GRH` is true in the standard natural
  numbers, then for `1 ≤ m` and `200 ≤ K`

      |chebyshev m K - 2 * chebyshev m (K / 2)| ≤ 40000 (m + 1)^4 √K (log K)^2,

  and `dyadic_gap_bound_real` is the same at a real cutoff `x ≥ 100`, for
  `chebyshev m ⌊2x⌋ - 2 * chebyshev m ⌊x⌋`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardChebyshev

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open SemanticForwardProgram SemanticForwardLogGaps
open Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_pow vonMangoldt_apply_prime
  vonMangoldt_ne_zero_iff vonMangoldt_nonneg vonMangoldt_le_log)

/-- The coefficient `gcd(m, n - 1) * Λ(n)` of the character-product Dirichlet series. -/
noncomputable def weight (m n : ℕ) : ℝ := (Nat.gcd m (n - 1) : ℝ) * vonMangoldt n

/-- The character-product Chebyshev sum `∑_{1 ≤ n ≤ N} gcd(m, n - 1) * Λ(n)`. -/
noncomputable def chebyshev (m N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, weight m n

/-- A sum of `f n * Λ n` over `1 ≤ n ≤ N`, written over the primes `p ≤ N` and the layers `j + 1`
with `j < log2 N` and `p ^ (j + 1) ≤ N`. -/
theorem sum_mul_vonMangoldt (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n * vonMangoldt n = ∑ p ∈ range (N + 1), if p.Prime then
      ∑ j ∈ range (Nat.log2 N), (if p ^ (j + 1) ≤ N then f (p ^ (j + 1)) * Real.log p else 0)
      else 0 := by
  have hR : (∑ p ∈ range (N + 1), if p.Prime then
      ∑ j ∈ range (Nat.log2 N), (if p ^ (j + 1) ≤ N then f (p ^ (j + 1)) * Real.log p else 0)
      else 0) =
      ∑ x ∈ (range (N + 1) ×ˢ range (Nat.log2 N)) with (x.1.Prime ∧ x.1 ^ (x.2 + 1) ≤ N),
        f (x.1 ^ (x.2 + 1)) * Real.log x.1 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · simp only [hp, if_true, true_and]
    · simp only [hp, if_false, false_and, Finset.sum_const_zero]
  have hL : ∑ n ∈ Icc 1 N, f n * vonMangoldt n =
      ∑ n ∈ Icc 1 N with IsPrimePow n, f n * vonMangoldt n := by
    refine (Finset.sum_filter_of_ne fun n _ hn => ?_).symm
    exact vonMangoldt_ne_zero_iff.1 (right_ne_zero_of_mul hn)
  rw [hR, hL]
  symm
  refine Finset.sum_nbij (fun x => x.1 ^ (x.2 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨p, j⟩ hx
    simp only [mem_filter, mem_product, mem_range] at hx
    obtain ⟨-, hp, hle⟩ := hx
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨Nat.one_le_pow _ _ hp.pos, hle⟩, hp.isPrimePow.pow (Nat.succ_ne_zero j)⟩
  · rintro ⟨p, j⟩ hx ⟨q, i⟩ hy hxy
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at hx hy
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj' hx.2.1 hy.2.1 (Nat.succ_ne_zero j) (Nat.succ_ne_zero i) hxy
    simp only [Prod.mk.injEq]
    exact ⟨h1, by omega⟩
  · intro n hn
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hn
    obtain ⟨⟨hn1, hnN⟩, hpp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
    have hple : p ≤ p ^ k := Nat.le_self_pow (Nat.pos_iff_ne_zero.1 hk) p
    have h2 : 2 ^ k ≤ N := (Nat.pow_le_pow_left hp.two_le k).trans hnN
    have hklog : k ≤ Nat.log2 N := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 h2
    refine ⟨(p, k - 1), ?_, ?_⟩
    · simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq]
      have hk' : k - 1 + 1 = k := by omega
      rw [hk']
      exact ⟨⟨by omega, by omega⟩, hp, hnN⟩
    · have hk' : k - 1 + 1 = k := by omega
      simp only [hk']
  · rintro ⟨p, j⟩ hx
    simp only [mem_filter, mem_product, mem_range] at hx
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero j), vonMangoldt_apply_prime hx.2.1]

/-- The Chebyshev sum over the primes and the layers. -/
theorem chebyshev_eq (m N : ℕ) :
    chebyshev m N = ∑ p ∈ range (N + 1), if p.Prime then
      ∑ j ∈ range (Nat.log2 N),
        (if p ^ (j + 1) ≤ N then (Nat.gcd m (p ^ (j + 1) - 1) : ℝ) * Real.log p else 0) else 0 :=
  sum_mul_vonMangoldt (fun n => (Nat.gcd m (n - 1) : ℝ)) N

/-- At a prime `p` and a layer `j + 1` the compiled exponent and the character coefficient agree in the
first layer and differ by at most `m` in the higher layers, which occur only for `p ≤ sqrt N`. -/
private theorem layer_term_bound {m : ℕ} (hm : 1 ≤ m) (N j : ℕ) {p : ℕ} (hp : p.Prime) :
    |(if p ^ (j + 1) ≤ N then (layerExponent m p (j + 1) : ℝ) * Real.log p else 0) -
      (if p ^ (j + 1) ≤ N then (Nat.gcd m (p ^ (j + 1) - 1) : ℝ) * Real.log p else 0)| ≤
      if p ≤ Nat.sqrt N then (m : ℝ) * Real.log N else 0 := by
  have hRHS : (0 : ℝ) ≤ if p ≤ Nat.sqrt N then (m : ℝ) * Real.log N else 0 := by
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)
    · exact le_rfl
  by_cases hle : p ^ (j + 1) ≤ N
  · simp only [if_pos hle]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h1 : layerExponent m p (0 + 1) = Nat.gcd m (p ^ (0 + 1) - 1) := by
        simpa using layerExponent_one hm hp
      rw [h1, sub_self, abs_zero]
      exact hRHS
    · have hp2 : p ^ 2 ≤ N :=
        (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ j + 1)).trans hle
      have hsq : p ≤ Nat.sqrt N := Nat.le_sqrt'.2 hp2
      have hpN : p ≤ N := (Nat.le_self_pow (by norm_num) p).trans hp2
      rw [if_pos hsq, ← sub_mul, abs_mul]
      have hr : (layerExponent m p (j + 1) : ℝ) ≤ m := by
        exact_mod_cast layerExponent_le m (j + 1) hp
      have hg : (Nat.gcd m (p ^ (j + 1) - 1) : ℝ) ≤ m := by
        exact_mod_cast Nat.gcd_le_left _ (by omega : 0 < m)
      have hr0 : (0 : ℝ) ≤ layerExponent m p (j + 1) := Nat.cast_nonneg _
      have hg0 : (0 : ℝ) ≤ Nat.gcd m (p ^ (j + 1) - 1) := Nat.cast_nonneg _
      have habs : |(layerExponent m p (j + 1) : ℝ) - Nat.gcd m (p ^ (j + 1) - 1)| ≤ m := by
        rw [abs_le]; constructor <;> linarith
      have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
      have hlog : Real.log p ≤ Real.log N :=
        Real.log_le_log (Nat.cast_pos.2 hp.pos) (by exact_mod_cast hpN)
      rw [abs_of_nonneg hlogp]
      exact mul_le_mul habs hlog hlogp (Nat.cast_nonneg _)
  · simp only [if_neg hle, sub_self, abs_zero]
    exact hRHS

/-- For `1 ≤ m`, the logarithm of the compiled product `A_m(N)` differs from the character-product
Chebyshev sum by at most `m * sqrt N * log2 N * log N`. -/
theorem abs_logProduct_sub_chebyshev_le {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    |logProduct m N - chebyshev m N| ≤
      (m : ℝ) * (Nat.sqrt N : ℝ) * (Nat.log2 N : ℝ) * Real.log N := by
  rw [logProduct_eq, chebyshev_eq, ← Finset.sum_sub_distrib]
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hpoint : ∀ p ∈ range (N + 1),
      |(if p.Prime then ∑ j ∈ range (Nat.log2 N),
          (if p ^ (j + 1) ≤ N then (layerExponent m p (j + 1) : ℝ) * Real.log p else 0) else 0) -
        (if p.Prime then ∑ j ∈ range (Nat.log2 N),
          (if p ^ (j + 1) ≤ N then (Nat.gcd m (p ^ (j + 1) - 1) : ℝ) * Real.log p else 0) else 0)| ≤
      if p ∈ Icc 1 (Nat.sqrt N) then (Nat.log2 N : ℝ) * ((m : ℝ) * Real.log N) else 0 := by
    intro p _
    have hRHS : (0 : ℝ) ≤
        if p ∈ Icc 1 (Nat.sqrt N) then (Nat.log2 N : ℝ) * ((m : ℝ) * Real.log N) else 0 := by
      split_ifs
      · positivity
      · exact le_rfl
    by_cases hp : p.Prime
    · simp only [if_pos hp]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => layer_term_bound hm N j hp).trans ?_
      rw [Finset.sum_const, card_range, nsmul_eq_mul]
      by_cases hs : p ≤ Nat.sqrt N
      · rw [if_pos hs, if_pos (mem_Icc.2 ⟨hp.one_le, hs⟩)]
      · rw [if_neg hs, MulZeroClass.mul_zero]
        exact hRHS
    · simp only [if_neg hp, sub_self, abs_zero]
      exact hRHS
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpoint).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (#{p ∈ range (N + 1) | p ∈ Icc 1 (Nat.sqrt N)} : ℝ) ≤ Nat.sqrt N := by
    have h1 : #{p ∈ range (N + 1) | p ∈ Icc 1 (Nat.sqrt N)} ≤ #(Icc 1 (Nat.sqrt N)) :=
      Finset.card_le_card fun p hp => (mem_filter.1 hp).2
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact_mod_cast h1
  calc (#{p ∈ range (N + 1) | p ∈ Icc 1 (Nat.sqrt N)} : ℝ) *
        ((Nat.log2 N : ℝ) * ((m : ℝ) * Real.log N))
      ≤ (Nat.sqrt N : ℝ) * ((Nat.log2 N : ℝ) * ((m : ℝ) * Real.log N)) := by
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (m : ℝ) * (Nat.sqrt N : ℝ) * (Nat.log2 N : ℝ) * Real.log N := by ring

/-- The weight `gcd(m, n - 1) * Λ(n)` is nonnegative. -/
theorem weight_nonneg (m n : ℕ) : 0 ≤ weight m n :=
  mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg

/-- For `1 ≤ m` the weight `gcd(m, n - 1) * Λ(n)` is at most `m * log n`. -/
theorem weight_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : weight m n ≤ (m : ℝ) * Real.log n := by
  have hg : (Nat.gcd m (n - 1) : ℝ) ≤ m := by
    exact_mod_cast Nat.gcd_le_left _ (by omega : 0 < m)
  exact mul_le_mul hg vonMangoldt_le_log vonMangoldt_nonneg (Nat.cast_nonneg _)

/-- The floor binary logarithm of a positive natural number is at most twice its natural logarithm. -/
private theorem log2_le_two_mul_log {a : ℕ} (ha : 0 < a) : (Nat.log2 a : ℝ) ≤ 2 * Real.log a := by
  have h := (log2_bounds ha).1
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h0 : (0 : ℝ) ≤ Nat.log2 a := Nat.cast_nonneg _
  nlinarith

/-- The real-number estimate that assembles the four pieces of the dyadic gap. -/
private theorem assemble {M s ℓ c sN b₂ b₁ q₂ q₁ l₂ l₁ : ℝ} (hM : 1 ≤ M) (hs : 1 ≤ s) (hℓ : 1 ≤ ℓ)
    (hc₁ : c ≤ 1) (hsN₀ : 0 ≤ sN) (hsN : sN ≤ s)
    (hb₂₀ : 0 ≤ b₂) (hb₂ : b₂ ≤ 2 * ℓ) (hb₁₀ : 0 ≤ b₁) (hb₁ : b₁ ≤ 2 * ℓ)
    (hq₂ : q₂ ≤ s) (hq₁ : q₁ ≤ s)
    (hl₂₀ : 0 ≤ l₂) (hl₂ : l₂ ≤ ℓ) (hl₁₀ : 0 ≤ l₁) (hl₁ : l₁ ≤ ℓ) :
    M * ℓ + M * q₂ * b₂ * l₂ + c * (sN * (4000 * (M + 1) ^ 4 * (1 + b₂) ^ 2) + 2) +
      2 * (M * q₁ * b₁ * l₁) ≤ 40000 * (M + 1) ^ 4 * s * ℓ ^ 2 := by
  have hM0 : 0 ≤ M := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hQ0 : 0 ≤ s * ℓ ^ 2 := by positivity
  have hℓQ : ℓ ≤ s * ℓ ^ 2 := by nlinarith
  have hP1 : M + 1 ≤ (M + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have hP0 : 0 ≤ (M + 1) ^ 4 := by positivity
  have G1 : c * (sN * (4000 * (M + 1) ^ 4 * (1 + b₂) ^ 2) + 2) ≤
      36000 * ((M + 1) ^ 4 * (s * ℓ ^ 2)) + 2 * (s * ℓ ^ 2) := by
    have hsq : (1 + b₂) ^ 2 ≤ 9 * ℓ ^ 2 := by
      have h3 : 1 + b₂ ≤ 3 * ℓ := by linarith
      calc (1 + b₂) ^ 2 ≤ (3 * ℓ) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
        _ = 9 * ℓ ^ 2 := by ring
    have hin : sN * (4000 * (M + 1) ^ 4 * (1 + b₂) ^ 2) ≤ s * (4000 * (M + 1) ^ 4 * (9 * ℓ ^ 2)) :=
      mul_le_mul hsN (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity) hs0
    calc c * (sN * (4000 * (M + 1) ^ 4 * (1 + b₂) ^ 2) + 2)
        ≤ 1 * (s * (4000 * (M + 1) ^ 4 * (9 * ℓ ^ 2)) + 2) :=
          mul_le_mul hc₁ (by linarith) (by positivity) (by norm_num)
      _ = 36000 * ((M + 1) ^ 4 * (s * ℓ ^ 2)) + 2 := by ring
      _ ≤ 36000 * ((M + 1) ^ 4 * (s * ℓ ^ 2)) + 2 * (s * ℓ ^ 2) := by linarith
  have G2 : M * q₂ * b₂ * l₂ ≤ 2 * (M * (s * ℓ ^ 2)) := by
    have a1 : M * q₂ ≤ M * s := mul_le_mul_of_nonneg_left hq₂ hM0
    have a2 : M * q₂ * b₂ ≤ M * s * (2 * ℓ) := mul_le_mul a1 hb₂ hb₂₀ (by positivity)
    calc M * q₂ * b₂ * l₂ ≤ M * s * (2 * ℓ) * ℓ := mul_le_mul a2 hl₂ hl₂₀ (by positivity)
      _ = 2 * (M * (s * ℓ ^ 2)) := by ring
  have G3 : M * q₁ * b₁ * l₁ ≤ 2 * (M * (s * ℓ ^ 2)) := by
    have a1 : M * q₁ ≤ M * s := mul_le_mul_of_nonneg_left hq₁ hM0
    have a2 : M * q₁ * b₁ ≤ M * s * (2 * ℓ) := mul_le_mul a1 hb₁ hb₁₀ (by positivity)
    calc M * q₁ * b₁ * l₁ ≤ M * s * (2 * ℓ) * ℓ := mul_le_mul a2 hl₁ hl₁₀ (by positivity)
      _ = 2 * (M * (s * ℓ ^ 2)) := by ring
  have G4 : M * ℓ ≤ M * (s * ℓ ^ 2) := mul_le_mul_of_nonneg_left hℓQ hM0
  have hMP : 7 * (M * (s * ℓ ^ 2)) + 2 * (s * ℓ ^ 2) ≤ 4000 * ((M + 1) ^ 4 * (s * ℓ ^ 2)) := by
    have h := mul_le_mul_of_nonneg_right (show 7 * M + 2 ≤ 4000 * (M + 1) ^ 4 by linarith) hQ0
    linarith
  have hfinal : 40000 * (M + 1) ^ 4 * s * ℓ ^ 2 = 40000 * ((M + 1) ^ 4 * (s * ℓ ^ 2)) := by ring
  rw [hfinal]
  generalize (M + 1) ^ 4 * (s * ℓ ^ 2) = PQ at *
  generalize M * (s * ℓ ^ 2) = MQ at *
  generalize s * ℓ ^ 2 = Q at *
  linarith

/-- The Chebyshev sum at `K` and at the even number `2 * (K / 2)` differ by at most one weight. -/
private theorem abs_chebyshev_sub_even_le {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    |chebyshev m K - chebyshev m (2 * (K / 2))| ≤ (m : ℝ) * Real.log K := by
  rcases Nat.mod_two_eq_zero_or_one K with hK | hK
  · have hK2 : 2 * (K / 2) = K := by omega
    rw [hK2, sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg K)
  · have hK2 : K = 2 * (K / 2) + 1 := by omega
    have hsum : chebyshev m K = chebyshev m (2 * (K / 2)) + weight m K := by
      unfold chebyshev
      conv_lhs => rw [hK2]
      rw [Finset.sum_Icc_succ_top (by omega), ← hK2]
    rw [hsum, add_sub_cancel_left, abs_of_nonneg (weight_nonneg m K)]
    exact weight_le hm K

/-- **Dyadic gaps of the character-product Chebyshev sum.** If the literal sentence
`RiemannIPRA.GRH` is true in the standard natural numbers, then for every `1 ≤ m` and `200 ≤ K`

    |chebyshev m K - 2 * chebyshev m (K / 2)| ≤ 40000 (m + 1)^4 √K (log K)^2. -/
theorem dyadic_gap_bound (h : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) {m : ℕ} (hm : 1 ≤ m)
    {K : ℕ} (hK : 200 ≤ K) :
    |chebyshev m K - 2 * chebyshev m (K / 2)| ≤
      40000 * ((m : ℝ) + 1) ^ 4 * √(K : ℝ) * Real.log K ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, N = K / 2 := ⟨_, rfl⟩
  rw [← hN]
  have hN100 : 100 ≤ N := by omega
  have h2NK : 2 * N ≤ K := by omega
  have hNK : N ≤ K := by omega
  have hN0 : 0 < N := by omega
  have h2N0 : 0 < 2 * N := by omega
  have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hK' : (200 : ℝ) ≤ K := by exact_mod_cast hK
  have hs1 : 1 ≤ √(K : ℝ) := by
    rw [Real.le_sqrt' (by norm_num)]
    linarith
  have hℓ1 : 1 ≤ Real.log (K : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hsqrtN : √(N : ℝ) ≤ √(K : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hNK)
  have hsq1 : (Nat.sqrt N : ℝ) ≤ √(K : ℝ) := Real.nat_sqrt_le_real_sqrt.trans hsqrtN
  have hsq2 : (Nat.sqrt (2 * N) : ℝ) ≤ √(K : ℝ) :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (by exact_mod_cast h2NK))
  have hlog1 : Real.log (N : ℝ) ≤ Real.log (K : ℝ) :=
    Real.log_le_log (by exact_mod_cast hN0) (by exact_mod_cast hNK)
  have hlog2 : Real.log ((2 * N : ℕ) : ℝ) ≤ Real.log (K : ℝ) :=
    Real.log_le_log (by exact_mod_cast h2N0) (by exact_mod_cast h2NK)
  have hb1 : (Nat.log2 N : ℝ) ≤ 2 * Real.log (K : ℝ) :=
    (log2_le_two_mul_log hN0).trans (by linarith)
  have hb2 : (Nat.log2 (2 * N) : ℝ) ≤ 2 * Real.log (K : ℝ) :=
    (log2_le_two_mul_log h2N0).trans (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have F1 := log_gap_bound h hm hN100
  have F2 := abs_logProduct_sub_chebyshev_le hm (2 * N)
  have F3 := abs_logProduct_sub_chebyshev_le hm N
  have F4 := abs_chebyshev_sub_even_le hm K
  rw [← hN] at F4
  have hsplit : chebyshev m K - 2 * chebyshev m N =
      (chebyshev m K - chebyshev m (2 * N)) - (logProduct m (2 * N) - chebyshev m (2 * N)) +
        (logProduct m (2 * N) - 2 * logProduct m N) + 2 * (logProduct m N - chebyshev m N) := by
    ring
  have habs : |chebyshev m K - 2 * chebyshev m N| ≤
      |chebyshev m K - chebyshev m (2 * N)| + |logProduct m (2 * N) - chebyshev m (2 * N)| +
        |logProduct m (2 * N) - 2 * logProduct m N| + 2 * |logProduct m N - chebyshev m N| := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl
  have hA := assemble hM1 hs1 hℓ1 hl2
    (Real.sqrt_nonneg (N : ℝ)) hsqrtN (Nat.cast_nonneg (Nat.log2 (2 * N))) hb2
    (Nat.cast_nonneg (Nat.log2 N)) hb1 hsq2 hsq1 (Real.log_natCast_nonneg (2 * N)) hlog2
    (Real.log_natCast_nonneg N) hlog1
  refine habs.trans (LE.le.trans ?_ hA)
  have F3' : 2 * |logProduct m N - chebyshev m N| ≤
      2 * ((m : ℝ) * (Nat.sqrt N : ℝ) * (Nat.log2 N : ℝ) * Real.log N) := by linarith
  exact add_le_add (add_le_add (add_le_add F4 F2) F1) F3'

/-- **Dyadic gaps at a real cutoff.** If the literal sentence `RiemannIPRA.GRH` is true in the standard
natural numbers, then for every `1 ≤ m` and every real `x ≥ 100`

    |chebyshev m ⌊2x⌋ - 2 * chebyshev m ⌊x⌋| ≤ 40000 (m + 1)^4 √(2x) (log (2x))^2. -/
theorem dyadic_gap_bound_real (h : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : 100 ≤ x) :
    |chebyshev m ⌊2 * x⌋₊ - 2 * chebyshev m ⌊x⌋₊| ≤
      40000 * ((m : ℝ) + 1) ^ 4 * √(2 * x) * Real.log (2 * x) ^ 2 := by
  have hfloor : ⌊x⌋₊ = ⌊2 * x⌋₊ / 2 := by
    rw [← Nat.floor_div_ofNat]
    congr 1
    ring
  have hK : 200 ≤ ⌊2 * x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hKx : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hK0 : (0 : ℝ) < ⌊2 * x⌋₊ := by exact_mod_cast (by omega : 0 < ⌊2 * x⌋₊)
  rw [hfloor]
  refine (dyadic_gap_bound h hm hK).trans ?_
  have hlog : Real.log (⌊2 * x⌋₊ : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hK0 hKx
  have hlog0 : 0 ≤ Real.log (⌊2 * x⌋₊ : ℝ) := Real.log_natCast_nonneg _
  have hsqrt : √(⌊2 * x⌋₊ : ℝ) ≤ √(2 * x) := Real.sqrt_le_sqrt hKx
  have hpow : Real.log (⌊2 * x⌋₊ : ℝ) ^ 2 ≤ Real.log (2 * x) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hpow (by positivity)
    (by positivity)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardChebyshev
