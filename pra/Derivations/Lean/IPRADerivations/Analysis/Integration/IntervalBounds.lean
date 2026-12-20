import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Uniform bounds for weighted interval integrals -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open Set MeasureTheory
open scoped Interval

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] {a b B E : ℝ}

/-- Bound the integral of a product using separate bounds on its factors. -/
theorem norm_integral_mul_le_of_bounds (hab : a ≤ b) (K f : ℝ → A)
    (hK : ∀ x ∈ Icc a b, ‖K x‖ ≤ B) (hf : ∀ x ∈ Icc a b, ‖f x‖ ≤ E) :
    ‖∫ x in a..b, K x * f x‖ ≤ B * E * (b-a) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * E) ?_).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.2 hab)])
  intro x hx
  rw [uIoc_of_le hab] at hx
  exact norm_mul_le_of_le (hK x (mem_Icc_of_Ioc hx)) (hf x (mem_Icc_of_Ioc hx))

/-- A uniform error in the second factor costs at most the interval length
times the bound on the common weight times the error. -/
theorem norm_weighted_integral_sub_le (hab : a ≤ b) (K f g : ℝ → A)
    (hK : ContinuousOn K (Icc a b)) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hcap : ∀ x ∈ Icc a b, ‖K x‖ ≤ B) (herr : ∀ x ∈ Icc a b, ‖f x-g x‖ ≤ E) :
    ‖(∫ x in a..b, K x*f x)-(∫ x in a..b, K x*g x)‖ ≤ (b-a)*B*E := by
  rw [← intervalIntegral.integral_sub
    ((hK.mul hf).intervalIntegrable_of_Icc hab : IntervalIntegrable (fun x => K x*f x) volume a b)
    ((hK.mul hg).intervalIntegrable_of_Icc hab : IntervalIntegrable (fun x => K x*g x) volume a b)]
  simp_rw [← mul_sub]
  exact (norm_integral_mul_le_of_bounds hab K (fun x => f x-g x) hcap herr).trans_eq
    (by rw [mul_comm _ (b-a), mul_assoc])

end LeanProofs.IPRA.Analysis
