import Mathlib.Analysis.Complex.Liouville

/-! # Cauchy estimates and stability of logarithmic derivatives

A uniform bound on a circle of radius `1/D` gives a derivative bound
at its centre with factor `D`. For logarithmic derivatives we also
control the two denominators. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ComplexEstimates

open Metric

/-- Cauchy's derivative estimate with the reciprocal of the radius as multiplier. -/
theorem norm_deriv_le_of_reciprocal_radius {f : ℂ → ℂ} {z : ℂ} {D M : ℝ}
    (hf : Differentiable ℂ f) (hD : 0 < D)
    (h : ∀ w : ℂ, ‖w-z‖ = 1/D → ‖f w‖ ≤ M) :
    ‖deriv f z‖ ≤ D*M := by
  have bound : ∀ w ∈ sphere z (1/D), ‖f w‖ ≤ M :=
    fun w hw => h w (by simpa only [mem_sphere,dist_eq_norm] using hw)
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (one_div_pos.2 hD) hf.diffContOnCl bound).trans_eq (by rw [one_div,div_inv_eq_mul,mul_comm])

/-- A circle of radius `1/256` around the rectangle stays in the indicated
part of the positive half-plane. A bound there controls the derivative. -/
theorem norm_deriv_le_of_rectangle {f : ℂ → ℂ} {z : ℂ} {J M : ℝ}
    (hf : Differentiable ℂ f) (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4)
    (hheight : |z.im| ≤ J+8)
    (h : ∀ w : ℂ, 1/128 ≤ w.re → ‖w‖ ≤ J+14 → ‖f w‖ ≤ M) :
    ‖deriv f z‖ ≤ 256*M := by
  refine norm_deriv_le_of_reciprocal_radius hf (by norm_num) ?_
  intro w hw
  have hre := (Complex.abs_re_le_norm (w-z)).trans_eq hw
  rw [Complex.sub_re] at hre
  refine h w (by linarith only [hleft,(abs_le.1 hre).1]) ?_
  have hz := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg (by linarith only [hleft])] at hz
  exact (norm_le_norm_sub_add w z).trans (by linarith only [hw,hz,hright,hheight])

/-- Compare the logarithmic quotients when both denominators have uniform margins. -/
theorem norm_quotient_difference_le (p p' f f' : ℂ) {μ ε ε' B : ℝ}
    (hμ : 0 < μ) (hp : μ/2 ≤ ‖p‖) (hf : μ ≤ ‖f‖)
    (hval : ‖p-f‖ ≤ ε) (hder : ‖p'-f'‖ ≤ ε') (hB : ‖f'‖ ≤ B) :
    ‖p'/p-f'/f‖ ≤ 2*ε'/μ+2*B*ε/μ^2 := by
  have hp₀ : 0 < ‖p‖ := (show 0 < μ/2 by positivity).trans_le hp
  have hf₀ : 0 < ‖f‖ := hμ.trans_le hf
  have heq : p'/p-f'/f = (p'-f')/p+f'*(f-p)/(p*f) := by
    field_simp [norm_pos_iff.1 hp₀,norm_pos_iff.1 hf₀]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_div,norm_mul,norm_mul,norm_sub_rev f p]
  calc
    _ ≤ ε'/(μ/2)+(B*ε)/((μ/2)*μ) := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right hder hp₀.le).trans
          (div_le_div_of_nonneg_left ((norm_nonneg _).trans hder) (by positivity) hp)
      · have hε := (norm_nonneg _).trans hval
        have hBn := (norm_nonneg _).trans hB
        have hden : μ/2*μ ≤ ‖p‖*‖f‖ := mul_le_mul hp hf hμ.le (norm_nonneg _)
        exact (div_le_div_of_nonneg_right (mul_le_mul hB hval (norm_nonneg _) hBn) (by positivity)).trans
          (div_le_div_of_nonneg_left (mul_nonneg hBn hε) (by positivity) hden)
    _ = _ := by field_simp [hμ.ne']

end LeanProofs.IPRA.Analysis.ComplexEstimates
