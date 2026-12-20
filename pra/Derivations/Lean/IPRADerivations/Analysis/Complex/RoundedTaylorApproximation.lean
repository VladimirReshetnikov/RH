import IPRADerivations.Analysis.Complex.TaylorDisk
import IPRADerivations.Analysis.Complex.CauchyDegreeBudget
import IPRADerivations.Analysis.Complex.GaussianTaylorGrid

/-! # Truncation and rounding on two nested Taylor disks

A bound on the outer disk controls the coefficients and the error on
the inner disk. The same degree and denominator work for any function
satisfying that bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorApproximation

open Metric FiniteCauchyApproximation GaussianTaylorGrid

/-- Geometric-tail degree cap for the requested value accuracy. -/
def terms (q J k : ℕ) : ℕ := CauchyDegreeBudget.terms (magnitude q J) (128*anchor J) k

/-- One denominator for all rounded shifted coefficients. -/
def denominator (q J k : ℕ) : ℕ :=
  4*2^k*(terms q J k+1)*(anchor J+1)^(terms q J k)

theorem grid_payment (q J k : ℕ) :
    (terms q J k : ℝ)*(2/(denominator q J k : ℝ))*((anchor J : ℝ)+1)^(terms q J k) ≤
      (1/2 : ℝ)^k/2 := by
  unfold denominator
  push_cast
  rw [one_div,inv_pow]
  generalize terms q J k = n
  let B : ℝ := (anchor J : ℝ)+1
  have hB : 0 < B := by positivity
  change (n : ℝ)*(2/(4*2^k*((n : ℝ)+1)*B^n))*B^n ≤ ((2 : ℝ)^k)⁻¹/2
  have h₂ : (0 : ℝ) < 2^k := by positivity
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have hb : 0 < B^n := by positivity
  have heq : (n : ℝ)*(2/(4*2^k*((n : ℝ)+1)*B^n))*B^n =
      ((n : ℝ)/((n : ℝ)+1))*(((2 : ℝ)^k)⁻¹/2) := by
    field_simp
    ring
  rw [heq]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hn).2 (by linarith only))

/-- The outer radius is at least one, so every coefficient is bounded by
the same constant as the function on the outer circle. -/
theorem coefficient_norm_le (q J j : ℕ) {f : ℂ → ℂ}
    (h : ∀ z ∈ closedBall (anchor J : ℂ) (outerRadius J), ‖f z‖ ≤ (magnitude q J : ℝ)) :
    ‖coefficient f (anchor J : ℂ) (outerRadius J) j‖ ≤ (magnitude q J : ℝ) := by
  have hR := one_le_outerRadius J
  have hR' := zero_lt_one.trans_le hR
  exact (norm_coefficient_le f _ hR'
    (fun z hz => h z (sphere_subset_closedBall hz)) j).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (by positivity) ((inv_le_one₀ hR').2 hR)))

/-- Taylor truncation uses half of the error allowance. -/
theorem truncation_error (q J k : ℕ) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (closedBall (anchor J : ℂ) (outerRadius J)))
    (h : ∀ z ∈ closedBall (anchor J : ℂ) (outerRadius J), ‖f z‖ ≤ (magnitude q J : ℝ))
    {z : ℂ} (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖f z-(shifted (coefficient f (anchor J : ℂ) (outerRadius J))
      (anchor J : ℂ) (terms q J k)).eval z‖ ≤ (1/2 : ℝ)^k/2 := by
  have hr := radius_facts J
  exact (shifted_cauchy_error f _ hr.1 hr.2.1 hd
    (fun w hw => h w (sphere_subset_closedBall hw)) (terms q J k) hz).trans
      (CauchyDegreeBudget.tail_le_half_precision (magnitude q J) (128*anchor J) k
        (by unfold anchor; positivity) (div_nonneg hr.1 (hr.1.trans_lt hr.2.1).le) (relative_gap J))

/-- The common denominator leaves the other half for rounding the coefficients. -/
theorem rounded_error (q J k : ℕ) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (closedBall (anchor J : ℂ) (outerRadius J)))
    (h : ∀ z ∈ closedBall (anchor J : ℂ) (outerRadius J), ‖f z‖ ≤ (magnitude q J : ℝ))
    {z : ℂ} (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖(shifted (snap (denominator q J k) ∘ coefficient f (anchor J : ℂ) (outerRadius J))
      (anchor J : ℂ) (terms q J k)).eval z - f z‖ ≤ (1/2 : ℝ)^k := by
  have htail := truncation_error q J k hd h hz
  rw [norm_sub_rev] at htail
  have hgrid := shifted_error (coefficient f (anchor J : ℂ) (outerRadius J)) (anchor J : ℂ) z
    (terms q J k) (denominator q J k) (by unfold denominator; positivity)
    (show 1 ≤ (anchor J : ℝ)+1 by linarith only [anchor_ge J])
    (hz.trans (by unfold innerRadius; linarith only))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hgrid.trans (grid_payment q J k)) htail).trans_eq (add_halves _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorApproximation
