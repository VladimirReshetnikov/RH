import IPRADerivations.Core.Header
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# The product of the Dirichlet `L`-functions of all moduli dividing `m`

Ordinary analytic number theory in Mathlib terms; nothing here refers to the arithmetic sentence.

For `1 ≤ m` let `lProduct m s` be the product of `L(s, χ)` over all Dirichlet characters `χ` modulo
`d`, over all divisors `d` of `m` (imprimitive characters included). The divisors are indexed as
`d = k + 1` with `k ∈ divisorIndex m`, which supplies the instance `NeZero (k + 1)`.

* `sum_characters_divisors`: for `1 ≤ n`, the sum of `χ(n)` over all these characters is
  `gcd(m, n - 1)`.
* `LSeries_coeff`: on `1 < re s` the Dirichlet series with coefficients
  `coeff m n = gcd(m, n - 1) * Λ(n)` converges absolutely and equals
  `- (lProduct m)'(s) / lProduct m s`; there `lProduct m s ≠ 0` (`lProduct_ne_zero`).
* `differentiableAt_lProduct`: `lProduct m` is complex differentiable away from `s = 1`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardDirichlet

open_ipra
open Finset
open ArithmeticFunction (vonMangoldt)
open DirichletCharacter

/-- The indices `k < m` with `k + 1 ∣ m`: the divisors of `m`, shifted by one. -/
def divisorIndex (m : ℕ) : Finset ℕ := (range m).filter fun k => (k + 1) ∣ m

/-- The product of the Dirichlet `L`-functions of all characters modulo all divisors of `m`. -/
noncomputable def lProduct (m : ℕ) (s : ℂ) : ℂ :=
  ∏ k ∈ divisorIndex m, ∏ χ : DirichletCharacter ℂ (k + 1), LFunction χ s

/-- The coefficient `gcd(m, n - 1) * Λ(n)` of the logarithmic derivative of `lProduct m`. -/
noncomputable def coeff (m n : ℕ) : ℂ := (Nat.gcd m (n - 1) : ℂ) * (vonMangoldt n : ℂ)

theorem mem_divisorIndex {m k : ℕ} : k ∈ divisorIndex m ↔ k < m ∧ (k + 1) ∣ m := by
  simp [divisorIndex]

/-- For `1 ≤ m` the index `m - 1` of the modulus `m` itself belongs to `divisorIndex m`. -/
theorem pred_mem_divisorIndex {m : ℕ} (hm : 1 ≤ m) : m - 1 ∈ divisorIndex m := by
  rw [mem_divisorIndex]
  exact ⟨by omega, by rw [Nat.sub_add_cancel hm]⟩

/-- A sum over `divisorIndex m` is a sum over the divisors of `m`. -/
theorem sum_divisorIndex {m : ℕ} (hm : m ≠ 0) (F : ℕ → ℕ) :
    ∑ k ∈ divisorIndex m, F (k + 1) = ∑ d ∈ m.divisors, F d := by
  refine Finset.sum_nbij' (fun k => k + 1) (fun d => d - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_divisorIndex] at hk
    exact Nat.mem_divisors.2 ⟨hk.2, hm⟩
  · intro d hd
    have hpos := Nat.pos_of_mem_divisors hd
    have hle := Nat.divisor_le hd
    rw [mem_divisorIndex, Nat.sub_add_cancel hpos]
    exact ⟨by omega, Nat.dvd_of_mem_divisors hd⟩
  · intro k _
    exact Nat.add_sub_cancel k 1
  · intro d hd
    exact Nat.sub_add_cancel (Nat.pos_of_mem_divisors hd)
  · intro k _
    rfl

/-- The totients of the common divisors of `m` and `n - 1` add up to `gcd(m, n - 1)`. -/
theorem sum_totient_divisorIndex {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    ∑ k ∈ divisorIndex m, (if (k + 1) ∣ n - 1 then (k + 1).totient else 0) = Nat.gcd m (n - 1) := by
  rw [sum_divisorIndex hm fun d => if d ∣ n - 1 then d.totient else 0, ← Finset.sum_filter]
  have hfilter : m.divisors.filter (fun d => d ∣ n - 1) = (Nat.gcd m (n - 1)).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff, hm,
      false_and, not_false_eq_true, and_true]
  rw [hfilter, Nat.sum_totient]

/-- Orthogonality for one modulus `d`: for `1 ≤ n` the sum of `χ(n)` over all characters modulo `d` is
`φ(d)` if `d ∣ n - 1` and `0` otherwise. -/
theorem sum_characters_natCast (d : ℕ) [NeZero d] {n : ℕ} (hn : 1 ≤ n) :
    ∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d) = if d ∣ n - 1 then (d.totient : ℂ) else 0 := by
  rw [DirichletCharacter.sum_characters_eq ℂ]
  have hiff : (n : ZMod d) = 1 ↔ d ∣ n - 1 := by
    rw [← Nat.cast_one (R := ZMod d), eq_comm, ZMod.natCast_eq_natCast_iff,
      Nat.modEq_iff_dvd' hn]
  simp only [hiff]

/-- For `1 ≤ m` and `1 ≤ n` the sum of `χ(n)` over all characters modulo all divisors of `m` is
`gcd(m, n - 1)`. -/
theorem sum_characters_divisors {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ divisorIndex m, ∑ χ : DirichletCharacter ℂ (k + 1), χ (n : ZMod (k + 1)) =
      (Nat.gcd m (n - 1) : ℂ) := by
  rw [← sum_totient_divisorIndex (by omega : m ≠ 0) n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_characters_natCast (k + 1) hn]
  split_ifs <;> simp

/-- The coefficient `gcd(m, n - 1) * Λ(n)` is the sum of the twists `χ(n) * Λ(n)` over all characters
modulo all divisors of `m`. -/
theorem coeff_eq_sum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    coeff m n = ∑ k ∈ divisorIndex m, ∑ χ : DirichletCharacter ℂ (k + 1),
      χ (n : ZMod (k + 1)) * (vonMangoldt n : ℂ) := by
  unfold coeff
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← sum_characters_divisors hm hn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]

/-- The twist of the von Mangoldt function by a character, as a function on `ℕ`. -/
private noncomputable def twist {N : ℕ} (χ : DirichletCharacter ℂ N) : ℕ → ℂ :=
  fun n => χ (n : ZMod N) * (vonMangoldt n : ℂ)

private theorem twist_summable {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (twist χ) s :=
  LSeriesSummable_twist_vonMangoldt χ hs

private theorem twist_LSeries {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeries (twist χ) s = -deriv (LFunction χ) s / LFunction χ s := by
  rw [deriv_LFunction_eq_deriv_LSeries χ hs, LFunction_eq_LSeries χ hs]
  exact LSeries_twist_vonMangoldt_eq χ hs

private theorem coeff_eq_sum_twist {m : ℕ} (hm : 1 ≤ m) :
    coeff m = ∑ k ∈ divisorIndex m, ∑ χ : DirichletCharacter ℂ (k + 1), twist χ := by
  funext n
  rw [coeff_eq_sum hm n, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_apply]
  rfl

/-- On `1 < re s` the Dirichlet series with coefficients `gcd(m, n - 1) * Λ(n)` converges
absolutely. -/
theorem LSeriesSummable_coeff {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (coeff m) s := by
  rw [coeff_eq_sum_twist hm]
  exact LSeriesSummable.sum fun k _ => LSeriesSummable.sum fun χ _ => twist_summable χ hs

/-- No factor of `lProduct m` vanishes on `1 < re s`. -/
theorem LFunction_ne_zero_of_one_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LFunction χ s ≠ 0 := by
  refine LFunction_ne_zero_of_one_le_re χ (Or.inr ?_) hs.le
  intro h
  rw [h, Complex.one_re] at hs
  exact lt_irrefl _ hs

/-- `lProduct m s ≠ 0` on `1 < re s`. -/
theorem lProduct_ne_zero (m : ℕ) {s : ℂ} (hs : 1 < s.re) : lProduct m s ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ =>
    Finset.prod_ne_zero_iff.2 fun χ _ => LFunction_ne_zero_of_one_lt_re χ hs

/-- `lProduct m` is complex differentiable at every `s ≠ 1`. -/
theorem differentiableAt_lProduct (m : ℕ) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (lProduct m) s := by
  unfold lProduct
  refine DifferentiableAt.fun_finsetProd fun k _ => ?_
  refine DifferentiableAt.fun_finsetProd fun χ _ => ?_
  exact differentiableAt_LFunction χ s (Or.inl hs)

/-- A zero of one factor is a zero of `lProduct m`. -/
theorem lProduct_eq_zero {m k : ℕ} (hk : k ∈ divisorIndex m) (χ : DirichletCharacter ℂ (k + 1))
    {s : ℂ} (h : LFunction χ s = 0) : lProduct m s = 0 :=
  Finset.prod_eq_zero hk (Finset.prod_eq_zero (Finset.mem_univ χ) h)

/-- On `1 < re s` the Dirichlet series with coefficients `gcd(m, n - 1) * Λ(n)` is the negative
logarithmic derivative of `lProduct m`. -/
theorem LSeries_coeff {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    LSeries (coeff m) s = -deriv (lProduct m) s / lProduct m s := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    exact lt_irrefl _ hs
  have hlog : logDeriv (lProduct m) s =
      ∑ k ∈ divisorIndex m, ∑ χ : DirichletCharacter ℂ (k + 1), logDeriv (LFunction χ) s := by
    have h1 := logDeriv_prod (s := divisorIndex m)
      (f := fun k z => ∏ χ : DirichletCharacter ℂ (k + 1), LFunction χ z) (x := s)
      (fun k _ => Finset.prod_ne_zero_iff.2 fun χ _ => LFunction_ne_zero_of_one_lt_re χ hs)
      (fun k _ => DifferentiableAt.fun_finsetProd fun χ _ =>
        differentiableAt_LFunction χ s (Or.inl hs1))
    refine h1.trans (Finset.sum_congr rfl fun k _ => ?_)
    exact logDeriv_prod (s := (Finset.univ : Finset (DirichletCharacter ℂ (k + 1))))
      (f := fun χ z => LFunction χ z) (x := s)
      (fun χ _ => LFunction_ne_zero_of_one_lt_re χ hs)
      (fun χ _ => differentiableAt_LFunction χ s (Or.inl hs1))
  rw [neg_div, ← logDeriv_apply, hlog, coeff_eq_sum_twist hm,
    LSeries_sum fun k _ => LSeriesSummable.sum fun χ _ => twist_summable χ hs,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LSeries_sum fun χ _ => twist_summable χ hs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [twist_LSeries χ hs, logDeriv_apply, neg_div]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardDirichlet
