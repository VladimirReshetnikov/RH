import IPRADerivations.Analysis.Inequalities.NormedRingEstimates
import Mathlib.Analysis.Complex.Basic

/-! # Finite sums of reciprocal differences

Each occurrence of a pole contributes separately. A common lower bound
on the denominators bounds both the sum and its change between two points.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

namespace RetainedRightContourPoleQuadrature

export LeanProofs.IPRA.Analysis.NormedRingEstimates (mul_difference)

variable {A : Type*} [NormedDivisionRing A]

/-- A reciprocal modulus on points separated from zero. -/
theorem inv_difference (a b : A) (η : ℝ) (hη : 0 < η)
    (ha : η ≤ ‖a‖) (hb : η ≤ ‖b‖) :
    ‖a⁻¹-b⁻¹‖ ≤ ‖a-b‖/η^2 := by
  rw [← dist_eq_norm, dist_inv_inv₀ (norm_pos_iff.mp (hη.trans_le ha))
    (norm_pos_iff.mp (hη.trans_le hb)), dist_eq_norm]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hη _)
    (by rw [pow_two]; exact mul_le_mul ha hb hη.le (norm_nonneg _))

/-- The reciprocal magnitude paid by a lower norm bound. -/
theorem inv_cap (a : A) (η : ℝ) (hη : 0 < η) (ha : η ≤ ‖a‖) :
    ‖a⁻¹‖ ≤ 1/η := by
  rw [norm_inv, inv_eq_one_div]
  exact one_div_le_one_div_of_le hη ha

end RetainedRightContourPoleQuadrature

namespace OneSidedPoleSums

open RetainedRightContourPoleQuadrature (inv_difference inv_cap)

variable {ι A : Type*} [NormedDivisionRing A]

/-- The indexed family can contain repeated values of `α`. -/
noncomputable def poleSum (roots : Finset ι) (α : ι → A) (z : A) : A :=
  ∑ i ∈ roots, (z-α i)⁻¹

theorem pole_sum_cap (roots : Finset ι) (α : ι → A) (η : ℝ) (z : A) (hη : 0 < η)
    (hz : ∀ i ∈ roots, η ≤ ‖z-α i‖) :
    ‖poleSum roots α z‖ ≤ (roots.card : ℝ)/η := by
  unfold poleSum
  calc
    _ ≤ ∑ _i ∈ roots, 1/η := norm_sum_le_of_le _ fun i hi => inv_cap _ η hη (hz i hi)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

theorem pole_sum_change (roots : Finset ι) (α : ι → A) (η : ℝ) (z w : A) (hη : 0 < η)
    (hz : ∀ i ∈ roots, η ≤ ‖z-α i‖) (hw : ∀ i ∈ roots, η ≤ ‖w-α i‖) :
    ‖poleSum roots α z-poleSum roots α w‖ ≤ ((roots.card : ℝ)/η^2)*‖z-w‖ := by
  rw [poleSum, poleSum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ roots, ‖z-w‖/η^2 := norm_sum_le_of_le _ fun i hi => by
      simpa only [sub_sub_sub_cancel_right] using inv_difference _ _ η hη (hz i hi) (hw i hi)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_mul_eq_mul_div]

/-- A real translation of a pole does not change its vertical clearance. -/
theorem horizontal_clearance (x : ℝ) (offset : ℕ) {p : ℂ} {T η : ℝ} (h : η ≤ |T-p.im|) :
    η ≤ ‖(⟨x,T⟩ : ℂ)-(p+(offset : ℂ))‖ := by
  apply h.trans
  simpa only [Complex.sub_im, Complex.add_im, Complex.natCast_im, _root_.add_zero] using
    Complex.abs_im_le_norm ((⟨x,T⟩ : ℂ)-(p+(offset : ℂ)))

theorem horizontal_sub_norm (T x u : ℝ) : ‖(⟨x,T⟩ : ℂ)-⟨u,T⟩‖ = |x-u| := by
  simp [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_sq_eq_abs]

end OneSidedPoleSums

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
