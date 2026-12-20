import IPRADerivations.Analysis.Complex.RoundedTaylorApproximation
import IPRADerivations.AnalyticNumberTheory.Zeta.PrincipalApproximantBounds

/-!
# Taylor polynomial from a finite principal approximant

The finite corrected Dirichlet sum uses explicit truncation to pay a
quarter of the requested error on the original outer disk. Taylor
truncation and a common Gaussian-rational coefficient denominator pay
the remaining error on the original inner disk.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorApproximation

open Complex DirichletCharacter Metric Set Polynomial
open FiniteCauchyApproximation
open GaussianTaylorGrid (snap)
open QuarticTaylorApproximation (anchor innerRadius outerRadius magnitude terms denominator
  anchor_ge radius_facts outer_disk_bounds rounded_error)
open PrincipalApproximantBounds (principalPartial principalPartial_error_le
  differentiable_principalPartial norm_principal_outer_disk_add_quarter)

/-- Truncation length for a quarter of the requested error on the outer disk. -/
def outerTruncationBase (q J k : ℕ) : ℕ :=
  512*q*(2*anchor J+1)*(2*anchor J)*2^k

def outerTruncation (q J k : ℕ) : ℕ := (outerTruncationBase q J k)^128

theorem partial_outer_error (q J k : ℕ) [NeZero q] {z : ℂ}
    (hz : z ∈ closedBall (anchor J : ℂ) (outerRadius J)) :
    ‖principalPartial q (outerTruncation q J k) z-LFunctionTrivChar₁ q z‖ ≤
      (1/2 : ℝ)^k/4 := by
  let A : ℝ := outerTruncationBase q J k
  let N := outerTruncation q J k
  let B : ℝ := 2*(anchor J : ℝ)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.2 hq
  have hB : 0 < B := by dsimp only [B]; linarith [anchor_ge J]
  have hA : 0 < A := by unfold A outerTruncationBase anchor; positivity
  have hN : 0 < N := by unfold N outerTruncation outerTruncationBase anchor; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hσ,hzB⟩ := outer_disk_bounds J hz
  have hz₀ : 0 < z.re := (by norm_num : (0 : ℝ) < 1/128).trans_le hσ
  have hsub : ‖z-1‖ ≤ B+1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hzB])
  have hroot : (N : ℝ)^(-(1/128) : ℝ) = A⁻¹ := by
    have hd : (N : ℝ) = A^128 := by unfold N A outerTruncation; push_cast; rfl
    rw [hd,← Real.rpow_natCast,← Real.rpow_mul hA.le]
    norm_num [Real.rpow_neg_one]
  have hp : (N : ℝ)^(-z.re)/z.re ≤ A⁻¹/(1/128) := by
    refine (div_le_div_of_nonneg_right ?_ hz₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hσ)
    rw [← hroot]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith only [hσ])
  have hcoef : ‖z-1‖*‖z‖ ≤ (B+1)*B := mul_le_mul hsub hzB (norm_nonneg _) (by positivity)
  refine (principalPartial_error_le q N hN hz₀).trans ?_
  calc
    _ ≤ (q : ℝ)*((B+1)*B*(A⁻¹/(1/128))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hcoef hp (by positivity) (by positivity)) hq'.le
    _ = _ := by
      have he : A = 512*(q : ℝ)*(B+1)*B*2^k := by unfold A outerTruncationBase B; push_cast; ring
      rw [he]
      simp only [one_div,inv_pow]
      field_simp [hq'.ne',hB.ne',show B+1 ≠ 0 by positivity]
      ring

theorem norm_partial_outer_disk (q J k : ℕ) [NeZero q] {z : ℂ}
    (hz : z ∈ closedBall (anchor J : ℂ) (outerRadius J)) :
    ‖principalPartial q (outerTruncation q J k) z‖ ≤ (magnitude q J : ℝ) := by
  have he := (partial_outer_error q J k hz).trans
    (div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num))
  exact (norm_le_norm_sub_add _ (LFunctionTrivChar₁ q z)).trans
    (by linarith only [he,norm_principal_outer_disk_add_quarter q J hz])

/-- Rounded coefficients come from the literal finite corrected sum. -/
noncomputable def approximant (q J k : ℕ) : Polynomial ℂ :=
  shifted (snap (denominator q J (k+1)) ∘ coefficient
    (principalPartial q (outerTruncation q J k)) (anchor J : ℂ) (outerRadius J))
    (anchor J : ℂ) (terms q J (k+1))

theorem approximant_degree_le (q J k : ℕ) :
    (approximant q J k).natDegree ≤ terms q J (k+1) := shifted_degree_le _ _ _

theorem approximant_error (q J k : ℕ) [NeZero q] {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖(approximant q J k).eval z-LFunctionTrivChar₁ q z‖ ≤ (1/2 : ℝ)^k := by
  let F := principalPartial q (outerTruncation q J k)
  have hround : ‖(approximant q J k).eval z - F z‖ ≤ (1/2 : ℝ)^(k+1) :=
    rounded_error q J (k+1) (differentiable_principalPartial q _).differentiableOn
      (fun _ hw => norm_partial_outer_disk q J k hw) hz
  have hz' := mem_closedBall.2 ((dist_eq_norm _ _).trans_le (hz.trans (radius_facts J).2.1.le))
  rw [pow_succ] at hround
  have herr : ‖F z-LFunctionTrivChar₁ q z‖ ≤ (1/2 : ℝ)^k/4 := partial_outer_error q J k hz'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F z) _).trans
    (by linarith only [hround,herr,show 0 ≤ (1/2 : ℝ)^k by positivity])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorApproximation
