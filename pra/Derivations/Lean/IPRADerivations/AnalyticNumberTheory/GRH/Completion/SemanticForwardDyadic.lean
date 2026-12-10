import IPRADerivations.Core.Header
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Analysis.MellinTransform

/-!
# The dyadic transform of a Dirichlet series

Ordinary analysis in Mathlib terms; nothing here refers to the arithmetic sentence or to
`L`-functions.

For a coefficient sequence `a : ℕ → ℂ` let `dyadic a n = a n - 2 * a (n / 2)` for even `n` and
`dyadic a n = a n` for odd `n`.

* `sum_dyadic`: the partial sums of `dyadic a` are `A(K) - 2 * A(K / 2)`, where `A` is the summatory
  function of `a`.
* `LSeries_dyadic`: where the Dirichlet series of `a` converges absolutely,
  `L(dyadic a, s) = (1 - 2^(1 - s)) * L(a, s)`.
* `transform b s` is the Mellin integral `∫_{t > 0} t^(-s - 1) B(⌊t⌋) dt` of the summatory function
  `B` of `b`. If `B(K) = O(K^r)` for every `r > 1/2`, it is complex differentiable at every `s` with
  `1/2 < re s` (`differentiableAt_transform`), and `L(b, s) = s * transform b s` wherever the series
  converges absolutely and `1/2 < re s` (`LSeries_eq_mul_transform`, for `b 1 = 0`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardDyadic

open_ipra
open Finset Filter Asymptotics MeasureTheory
open scoped Topology

/-- The coefficients of `(1 - 2^(1 - s)) * L(a, s)`: `a n - 2 * a (n / 2)` for even `n`, and `a n`
for odd `n`. -/
noncomputable def dyadic (a : ℕ → ℂ) (n : ℕ) : ℂ := a n - if 2 ∣ n then 2 * a (n / 2) else 0

/-- The coefficients of `2^(-s) * L(a, s)`: `a (n / 2)` for even `n`, and `0` for odd `n`. -/
noncomputable def halfShift (a : ℕ → ℂ) (n : ℕ) : ℂ := if 2 ∣ n then a (n / 2) else 0

theorem dyadic_eq (a : ℕ → ℂ) : dyadic a = a - (2 : ℂ) • halfShift a := by
  ext n; simp only [dyadic, halfShift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The partial sums of the half shift: `∑_{k ≤ K} halfShift a k = ∑_{j ≤ K / 2} a j`. -/
theorem sum_halfShift (a : ℕ → ℂ) (K : ℕ) :
    ∑ k ∈ Icc 1 K, halfShift a k = ∑ j ∈ Icc 1 (K / 2), a j := by
  unfold halfShift; rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (· / 2) (2 * ·) ?_ ?_ ?_ (fun _ _ => by omega) (fun _ _ => rfl)
  · rintro k hk; simp only [mem_filter, mem_Icc] at hk ⊢; obtain ⟨⟨_, _⟩, c, rfl⟩ := hk; omega
  · intro j hj; simp only [mem_Icc, mem_filter] at hj ⊢; exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
  · rintro k hk; simp only [mem_filter, mem_Icc] at hk; obtain ⟨-, c, rfl⟩ := hk; omega

/-- The partial sums of `dyadic a` are `A(K) - 2 * A(K / 2)`. -/
theorem sum_dyadic (a : ℕ → ℂ) (K : ℕ) :
    ∑ k ∈ Icc 1 K, dyadic a k = ∑ k ∈ Icc 1 K, a k - 2 * ∑ j ∈ Icc 1 (K / 2), a j := by
  rw [← sum_halfShift, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp only [dyadic, halfShift]; split_ifs <;> simp

/-- If `L(a, s)` converges absolutely with sum `l`, then the Dirichlet series of the half shift
converges absolutely with sum `2^(-s) * l`. -/
theorem LSeriesHasSum_halfShift {a : ℕ → ℂ} {s l : ℂ} (h : LSeriesHasSum a s l) :
    LSeriesHasSum (halfShift a) s ((2 : ℂ) ^ (-s) * l) := by
  have hinj : Function.Injective (2 * · : ℕ → ℕ) := fun _ _ hij => by dsimp at hij; omega
  have hzero : ∀ n ∉ Set.range (2 * · : ℕ → ℕ), LSeries.term (halfShift a) s n = 0 := by
    intro n hn
    have h2 : ¬ 2 ∣ n := fun ⟨c, hc⟩ => hn ⟨c, hc.symm⟩
    rw [LSeries.term_def]; split_ifs <;> simp [halfShift, h2]
  refine (hinj.hasSum_iff hzero).1 ?_
  have hfun : LSeries.term (halfShift a) s ∘ (2 * ·) = fun j => (2 : ℂ) ^ (-s) * LSeries.term a s j := by
    funext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [LSeries.term_def]
    · simp only [Function.comp_apply]
      rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero (by omega), halfShift,
        if_pos ⟨j, rfl⟩, show 2 * j / 2 = j by omega, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
        Nat.cast_ofNat, Complex.cpow_neg]
      field_simp
  exact hfun ▸ h.mul_left _

/-- Where the Dirichlet series of `a` converges absolutely, so does that of `dyadic a`. -/
theorem LSeriesSummable_dyadic {a : ℕ → ℂ} {s : ℂ} (h : LSeriesSummable a s) :
    LSeriesSummable (dyadic a) s := by
  rw [dyadic_eq]; exact h.sub ((LSeriesHasSum_halfShift h.LSeriesHasSum).LSeriesSummable.smul 2)

/-- Where the Dirichlet series of `a` converges absolutely,
`L(dyadic a, s) = (1 - 2^(1 - s)) * L(a, s)`. -/
theorem LSeries_dyadic {a : ℕ → ℂ} {s : ℂ} (h : LSeriesSummable a s) :
    LSeries (dyadic a) s = (1 - (2 : ℂ) ^ (1 - s)) * LSeries a s := by
  have hhalf := LSeriesHasSum_halfShift h.LSeriesHasSum
  rw [dyadic_eq, LSeries_sub h (hhalf.LSeriesSummable.smul 2), LSeries_smul, hhalf.LSeries_eq,
    show (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]]
  ring

/-! ## The Mellin integral of the summatory function -/

/-- The summatory function `t ↦ ∑_{1 ≤ k ≤ t} b k` of a coefficient sequence, at a real cutoff. -/
noncomputable def partialSum (b : ℕ → ℂ) (t : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊t⌋₊, b k

/-- The Mellin integral `∫_{t > 0} t^(-s - 1) * partialSum b t dt`. -/
noncomputable def transform (b : ℕ → ℂ) (s : ℂ) : ℂ := mellin (partialSum b) (-s)

theorem partialSum_eq_zero_of_lt_one (b : ℕ → ℂ) {t : ℝ} (ht : t < 1) : partialSum b t = 0 := by
  simp [partialSum, Nat.floor_eq_zero.2 ht]

theorem locallyIntegrableOn_partialSum (b : ℕ → ℂ) :
    LocallyIntegrableOn (partialSum b) (Set.Ioi 0) := by
  rw [show partialSum b = fun t => (1 : ℂ) * ∑ k ∈ Icc 1 ⌊t⌋₊, b k by ext t; simp [partialSum]]
  exact (locallyIntegrableOn_mul_sum_Icc (m := 1) b le_rfl
    (g := fun _ => (1 : ℂ)) (locallyIntegrableOn_const 1)).mono_set Set.Ioi_subset_Ici_self

theorem isBigO_partialSum {b : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, b k) =O[atTop] fun n : ℕ => (n : ℝ) ^ r) :
    partialSum b =O[atTop] fun t : ℝ => t ^ r :=
  (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
    isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0)

/-- If the partial sums of `b` are `O(K^r)` for every `r > 1/2`, the transform is complex
differentiable at every `s` with `1/2 < re s`. -/
theorem differentiableAt_transform {b : ℕ → ℂ}
    (hO : ∀ r : ℝ, 1 / 2 < r →
      (fun n : ℕ => ∑ k ∈ Icc 1 n, b k) =O[atTop] fun n : ℕ => (n : ℝ) ^ r)
    {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (transform b) s := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hs
  have htop : partialSum b =O[atTop] fun t : ℝ => t ^ (-(-r)) := by
    simpa only [neg_neg] using isBigO_partialSum (by linarith : 0 ≤ r) (hO r hr1)
  have hbot : partialSum b =O[𝓝[>] 0] fun t : ℝ => t ^ (-((-s).re - 1)) :=
    (isBigO_zero _ _).congr' (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      exact (partialSum_eq_zero_of_lt_one b ht.2).symm) EventuallyEq.rfl
  exact (mellin_differentiableAt_of_isBigO_rpow (locallyIntegrableOn_partialSum b) htop
    (by rw [Complex.neg_re]; linarith) hbot (by linarith)).comp s differentiableAt_id.neg

/-- For `b 1 = 0`, `0 ≤ r < re s`, partial sums `O(K^r)` and an absolutely convergent Dirichlet
series, `L(b, s) = s * transform b s`. -/
theorem LSeries_eq_mul_transform {b : ℕ → ℂ} (hb : b 1 = 0) {r : ℝ} (hr : 0 ≤ r) {s : ℂ}
    (hs : r < s.re) (hS : LSeriesSummable b s)
    (hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, b k) =O[atTop] fun n : ℕ => (n : ℝ) ^ r) :
    LSeries b s = s * transform b s := by
  rw [LSeries_eq_mul_integral b hr hs hS hO]
  congr 1; unfold transform mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi zero_le_one)]
  · exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by
      simp only [partialSum, smul_eq_mul]; rw [_root_.mul_comm, neg_add']
  · intro t ht
    simp only [Set.mem_sdiff, Set.mem_Ioi, not_lt] at ht
    have hzero : partialSum b t = 0 := ht.2.lt_or_eq.elim (partialSum_eq_zero_of_lt_one b)
      (fun h1 => by simp [partialSum, h1, hb])
    rw [hzero, smul_zero]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardDyadic
