import IPRADerivations.Analysis.Complex.CoordinateLines
import IPRADerivations.Analysis.Complex.Contours.OneSidedKernelVariation
import IPRADerivations.Analysis.Complex.Contours.OneSidedPoleSums
import IPRADerivations.AnalyticNumberTheory.Perron.OneSidedPerronInversion

/-! # Finite reciprocal sums on the Euler line -/

set_option autoImplicit false

open LeanProofs.IPRA.Analysis.Complex.CoordinateLines (vertical_sub_norm)

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourPoleQuadrature

open LeanProofs.IPRA.Analysis.NormedRingEstimates (norm_mul_sub_mul_le_of_change)
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_eq)
open OneSidedHorizontalError (smoothingKernel norm_smoothingKernel_le_right)

theorem norm_euler_difference (t u : ℝ) : ‖eulerPoint t-eulerPoint u‖ = |t-u| := by
  rw [eulerPoint_eq, eulerPoint_eq, vertical_sub_norm]

/-- Each index contributes one pole, allowing repeated root values. -/
noncomputable def poleSum {ι : Type*} (roots : Finset ι) (α : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ roots, (eulerPoint t-α i)⁻¹

theorem pole_sum_cap {ι : Type*} (roots : Finset ι) (α : ι → ℂ) (η t : ℝ) (hη : 0 < η)
    (ht : ∀ i ∈ roots, η ≤ ‖eulerPoint t-α i‖) :
    ‖poleSum roots α t‖ ≤ (roots.card : ℝ)/η :=
  OneSidedPoleSums.pole_sum_cap roots α η (eulerPoint t) hη ht

theorem pole_sum_change {ι : Type*} (roots : Finset ι) (α : ι → ℂ) (η t u : ℝ) (hη : 0 < η)
    (ht : ∀ i ∈ roots, η ≤ ‖eulerPoint t-α i‖) (hu : ∀ i ∈ roots, η ≤ ‖eulerPoint u-α i‖) :
    ‖poleSum roots α t-poleSum roots α u‖ ≤ ((roots.card : ℝ)/η^2)*|t-u| := by
  exact (OneSidedPoleSums.pole_sum_change roots α η (eulerPoint t) (eulerPoint u) hη ht hu).trans_eq
    (by rw [norm_euler_difference])

private theorem euler_distances (t : ℝ) :
    1 ≤ ‖eulerPoint t‖ ∧ 1 ≤ ‖eulerPoint t+1‖ := by
  constructor <;> refine le_trans ?_ (Complex.re_le_norm _) <;> norm_num [eulerPoint_re]

/-- The actual smoothing kernel on Re = 2 has a polynomial Lipschitz
bound in the integer endpoints and interval length. -/
theorem kernel_lipschitz (y h : ℕ) (hy : 0 < y) (hh : 0 < h) (t u : ℝ) :
    let Y := y+h
    let K := fun v => smoothingKernel y Y h (eulerPoint v)
    ‖K t-K u‖ ≤ (3*((Y : ℝ)^4+(y : ℝ)^4)/(h : ℝ))*|t-u| := by
  intro Y K
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hY : (1 : ℝ) ≤ Y := by exact_mod_cast Nat.add_pos_left hy h
  have hK := OneSidedKernelVariation.kernel_change hy' hY (Nat.cast_pos.mpr hh : (0 : ℝ) < h).le
    zero_lt_one (eulerPoint_re t).le (eulerPoint_re u).le (euler_distances t) (euler_distances u)
  rw [norm_euler_difference, one_pow, one_pow, div_one, div_one] at hK
  refine hK.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (abs_nonneg _))
  linarith only [pow_le_pow_right₀ hy' (by decide : 3 ≤ 4), pow_le_pow_right₀ hY (by decide : 3 ≤ 4)]

/-- A uniform root clearance gives a concrete modulus of the weighted pole sum. -/
theorem weighted_pole_sum_change {ι : Type*} (roots : Finset ι) (α : ι → ℂ)
    (y h : ℕ) (hy : 0 < y) (hh : 0 < h) (η t u : ℝ) (hη : 0 < η)
    (ht : ∀ i ∈ roots, η ≤ ‖eulerPoint t-α i‖) (hu : ∀ i ∈ roots, η ≤ ‖eulerPoint u-α i‖) :
    let Y := y+h
    let K := fun v => smoothingKernel y Y h (eulerPoint v)
    let F := fun v => Complex.I*K v*poleSum roots α v
    let L := (3*((Y : ℝ)^4+(y : ℝ)^4)/(h : ℝ))*((roots.card : ℝ)/η) +
      (Y : ℝ)^2*((roots.card : ℝ)/η^2)
    ‖F t-F u‖ ≤ L*|t-u| := by
  intro Y K F L
  change ‖Complex.I*K t*poleSum roots α t-Complex.I*K u*poleSum roots α u‖ ≤ _
  rw [_root_.mul_assoc, _root_.mul_assoc, ← mul_sub, norm_mul, Complex.norm_I, _root_.one_mul]
  exact norm_mul_sub_mul_le_of_change (kernel_lipschitz y h hy hh t u)
    (pole_sum_change roots α η t u hη ht hu) (pole_sum_cap roots α η t hη ht)
    (norm_smoothingKernel_le_right (by exact_mod_cast hy) (by exact_mod_cast hh)
      (by simp [Y]) (eulerPoint_re u))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourPoleQuadrature
