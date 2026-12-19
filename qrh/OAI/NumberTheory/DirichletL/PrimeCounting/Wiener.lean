-- Adapted for Lean and Mathlib 4.36 by RH Contributors.
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.WienerIkehara

/-!
The prime-counting arguments use the interface of `PrimeNumberTheoremAnd.Wiener`
at c39a751132c88b6e8080b74c74023fd95b3d8be0. Mathlib now proves the Chebyshev
bound and the Wiener–Ikehara theorem with the same half-open summation range.
-/

namespace OAI

open Filter ArithmeticFunction LSeries
open scoped Topology LSeries.notation

noncomputable section

def cumsum {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) : E :=
  ∑ n ∈ Finset.range N, f n

lemma cumsum_nonneg {f : ℕ → ℝ} (hf : 0 ≤ f) : 0 ≤ cumsum f :=
  fun _ ↦ Finset.sum_nonneg fun n _ ↦ hf n

def nterm (f : ℕ → ℂ) (σ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ‖f n‖ / n ^ σ

lemma nterm_eq_norm_term {f : ℕ → ℂ} {σ : ℝ} {n : ℕ} :
    nterm f σ n = ‖term f σ n‖ :=
  (LSeries.norm_term_eq f σ n).symm

lemma norm_term_eq_nterm_re {f : ℕ → ℂ} (s : ℂ) {n : ℕ} :
    ‖term f s n‖ = nterm f s.re n :=
  LSeries.norm_term_eq f s n

theorem vonMangoldt_cheby :
    ∃ C : ℝ, ∀ N : ℕ, cumsum (fun n ↦ ‖(vonMangoldt n : ℂ)‖) N ≤ C * N := by
  refine ⟨Real.log 4 + 4, fun N ↦ ?_⟩
  simpa only [cumsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    using Chebyshev.sum_range_vonMangoldt_le N

-- Mathlib derives summability from the Chebyshev bound.
theorem WienerIkeharaTheorem' {f : ℕ → ℝ} {A : ℝ} {G : ℂ → ℂ} (hpos : 0 ≤ f)
    (_hf : ∀ σ : ℝ, 1 < σ → Summable (nterm ↗f σ))
    (hcheby : ∃ C : ℝ, ∀ N : ℕ, cumsum (fun n ↦ ‖(f n : ℂ)‖) N ≤ C * N)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries ↗f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N ↦ cumsum f N / N) atTop (𝓝 A) := by
  obtain ⟨C, bound⟩ := hcheby
  refine WienerIkehara.tendsto_sum_range_div (C := C) ?_ hG hG' hpos
  intro N
  have hf (n : ℕ) : 0 ≤ f n := hpos n
  simpa only [cumsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf _)] using bound N

end

end OAI
