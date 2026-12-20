import Mathlib.Analysis.Complex.Basic

/-! # Horizontal and vertical lines in the complex plane -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.Complex.CoordinateLines

theorem horizontal_sub_norm (t x y : ℝ) : ‖(⟨x,t⟩ : ℂ)-⟨y,t⟩‖ = |x-y| := by
  simp [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_sq_eq_abs]

theorem vertical_sub_norm (x t u : ℝ) : ‖(⟨x,t⟩ : ℂ)-⟨x,u⟩‖ = |t-u| := by
  simp [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_sq_eq_abs]

theorem continuous_horizontal_line (t : ℝ) : Continuous (fun x : ℝ => (⟨x,t⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem continuous_vertical_line (x : ℝ) : Continuous (fun t : ℝ => (⟨x,t⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)

end LeanProofs.IPRA.Analysis.Complex.CoordinateLines
