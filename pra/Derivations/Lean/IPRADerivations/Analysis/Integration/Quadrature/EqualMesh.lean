import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Left-endpoint integration on an equal mesh

For an `L`-Lipschitz integrand, each cell of width `δ` contributes at most
`L * δ^2` to the error. Approximate weights add the pointwise weight error
times a bound on the sampled factor.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.EqualMesh

open Set MeasureTheory
open scoped Interval BigOperators

/-- Left-endpoint quadrature with an explicit equal-mesh error. -/
theorem error_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (g : ℝ → X) (a δ L : ℝ) (M : ℕ) (hδ : 0 ≤ δ)
    (hL : ∀ t ∈ Icc a (a+(M : ℝ)*δ), ∀ u ∈ Icc a (a+(M : ℝ)*δ),
      ‖g t-g u‖ ≤ L*|t-u|)
    (hL₀ : 0 ≤ L) :
    ‖(∫ t in a..a+(M : ℝ)*δ, g t) -
      ∑ i ∈ Finset.range M, δ • g (a+(i : ℝ)*δ)‖ ≤ (M : ℝ)*L*δ^2 := by
  have hg : ContinuousOn g (Icc a (a+(M : ℝ)*δ)) :=
    (lipschitzOnWith_iff_dist_le_mul (K := ⟨L,hL₀⟩).2 fun t ht u hu => by
      change dist (g t) (g u) ≤ L*dist t u
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hL t ht u hu).continuousOn
  let node (i : ℕ) := a+(i : ℝ)*δ
  have mono : Monotone node := by
    intro i j hij
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact _root_.add_le_add_right (mul_le_mul_of_nonneg_right hij' hδ) a
  have step (i : ℕ) : node (i+1)-node i = δ := by simp only [node,Nat.cast_add,Nat.cast_one]; ring
  have start : node 0 = a := by simp [node]
  have sub (i : ℕ) (hi : i < M) : Icc (node i) (node (i+1)) ⊆ Icc a (node M) := by
    rw [← start]
    exact Icc_subset_Icc (mono (Nat.zero_le _)) (mono (Nat.succ_le_of_lt hi))
  have integrable (i : ℕ) (hi : i < M) : IntervalIntegrable g volume (node i) (node (i+1)) :=
    (hg.mono (sub i hi)).intervalIntegrable_of_Icc (mono (Nat.le_succ _))
  have split := intervalIntegral.sum_integral_adjacent_intervals integrable
  rw [start] at split
  rw [← split, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ Finset.range M, (L*δ)*δ := norm_sum_le_of_le _ fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have hconst : (∫ _t in node i..node (i+1), g (node i)) = δ • g (node i) := by
        rw [intervalIntegral.integral_const,step]
      rw [← hconst,← intervalIntegral.integral_sub (integrable i hi') (intervalIntegrable_const)]
      have hm := mono (Nat.le_succ i)
      have hn : node i ∈ Icc a (node M) := sub i hi' ⟨le_rfl,hm⟩
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := node i) (b := node (i+1)) (C := L*δ) (f := fun t => g t-g (node i)) (by
          intro t ht
          rw [uIoc_of_le hm] at ht
          have hu := hL t (sub i hi' ⟨ht.1.le,ht.2⟩) (node i) hn
          rw [abs_of_nonneg (sub_nonneg.2 ht.1.le)] at hu
          exact hu.trans (mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 _).trans_eq (step i)) hL₀))
      rwa [abs_of_nonneg (sub_nonneg.2 hm),step] at bound
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

/-- Real-valued rule with a common mesh width factored out of the sum. -/
theorem real_error (g : ℝ → ℝ) (a b δ L : ℝ) (M : ℕ)
    (hδ : 0 ≤ δ) (hend : a+(M : ℝ)*δ = b) (hL₀ : 0 ≤ L)
    (hL : ∀ t u, |g t-g u| ≤ L*|t-u|) :
    |(∫ t in a..b, g t) - δ*∑ i ∈ Finset.range M, g (a+(i : ℝ)*δ)| ≤ (M : ℝ)*L*δ^2 := by
  simpa only [hend, Real.norm_eq_abs, smul_eq_mul, ← Finset.mul_sum] using
    error_smul g a δ L M hδ
      (fun t _ u _ => by rw [Real.norm_eq_abs]; exact hL t u) hL₀

/-- Left-endpoint quadrature with an explicit equal-mesh error. -/
theorem equal_mesh_error (g : ℝ → ℂ) (a δ L : ℝ) (M : ℕ) (hδ : 0 ≤ δ)
    (hL : ∀ t ∈ Icc a (a+(M : ℝ)*δ), ∀ u ∈ Icc a (a+(M : ℝ)*δ),
      ‖g t-g u‖ ≤ L*|t-u|)
    (hL₀ : 0 ≤ L) :
    ‖(∫ t in a..a+(M : ℝ)*δ, g t) -
      ∑ i ∈ Finset.range M, (δ : ℂ)*g (a+(i : ℝ)*δ)‖ ≤ (M : ℝ)*L*δ^2 := by
  simpa only [Complex.real_smul] using error_smul g a δ L M hδ hL hL₀

/-- Integrate a product by sampling its second factor with approximate
weights for the first. Each weight already includes the cell width. -/
theorem sampled_error (K g : ℝ → ℂ) (weight : ℕ → ℂ) (node : ℕ → ℝ)
    {a b δ L B E : ℝ} {M : ℕ} (hδ : 0 ≤ δ) (hend : a+(M : ℝ)*δ = b)
    (hnode : ∀ i : ℕ, a+(i : ℝ)*δ = node i) (hL₀ : 0 ≤ L)
    (hL : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ‖K t*g t-K u*g u‖ ≤ L*|t-u|)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ B)
    (hw : ∀ i < M, ‖(δ : ℂ)*K (node i)-weight i‖ ≤ E) :
    ‖(∫ t in a..b, K t*g t) - ∑ i ∈ Finset.range M, weight i*g (node i)‖ ≤
      (M : ℝ)*(L*δ^2+E*B) := by
  have quad := equal_mesh_error (fun t => K t*g t) a δ L M hδ
    (by rw [hend]; exact hL) hL₀
  rw [hend] at quad
  simp_rw [hnode] at quad
  rw [mul_add, ← mul_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add quad ?_)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ Finset.range M, E*B := norm_sum_le_of_le _ fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have hm : node i ∈ Icc a b := by
        rw [← hnode]
        exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ),
          (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi'.le) hδ) a).trans_eq hend⟩
      rw [← mul_assoc, ← sub_mul]
      exact norm_mul_le_of_le (hw i hi') (hg _ hm)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end LeanProofs.IPRA.Analysis.EqualMesh
