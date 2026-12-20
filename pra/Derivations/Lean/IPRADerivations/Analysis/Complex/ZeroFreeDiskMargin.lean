import IPRADerivations.Analysis.Complex.PositiveRealDerivative
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A quantitative modulus bound on a holomorphic zero-free disk

A primitive of the logarithmic derivative gives a holomorphic logarithm on
the disk. Harnack's inequality then bounds the loss from its center.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeDiskMargin

open Metric Set

private theorem exists_log_on_ball (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hnz : ∀ z ∈ ball (0 : ℂ) R, f z ≠ 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, Complex.exp (G z) = f z := by
  have ha : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  obtain ⟨g,hg⟩ := ((hf.deriv isOpen_ball).div hf hnz).isExactOn_ball
  let G := fun z => g z-g 0+Complex.log (f 0)
  have hG (z : ℂ) (hz : z ∈ ball 0 R) : HasDerivAt G (deriv f z/f z) z :=
    ((hg z hz).sub_const (g 0)).add_const (Complex.log (f 0))
  refine ⟨G,fun z hz => (hG z hz).differentiableAt.differentiableWithinAt,?_⟩
  let W := fun z => Complex.exp (-G z)*f z
  have hW (z : ℂ) (hz : z ∈ ball 0 R) : HasDerivAt W 0 z := by
    have hd := (((hG z hz).neg).cexp).mul
      ((hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
    have he : Complex.exp (-G z) * -(deriv f z/f z) * f z +
        Complex.exp (-G z) * deriv f z = 0 := by
      field_simp [hnz z hz]; ring
    change HasDerivAt W (Complex.exp (-G z) * -(deriv f z/f z) * f z +
      Complex.exp (-G z) * deriv f z) z at hd
    rwa [he] at hd
  have hWzero : W 0 = 1 := by
    simp only [W,G,sub_self,zero_add,Complex.exp_neg,Complex.exp_log (hnz 0 ha)]
    exact inv_mul_cancel₀ (hnz 0 ha)
  intro z hz
  have hconstant := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
    (fun z hz => (hW z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hW z hz).deriv) hz ha
  have h : (Complex.exp (G z))⁻¹*f z = 1 := by
    simpa only [W,Complex.exp_neg] using hconstant.trans hWzero
  exact (inv_mul_eq_one₀ (Complex.exp_ne_zero _)).1 h

/-- Given an upper bound and a positive center value, Harnack bounds
the loss of modulus in logarithmic scale at every interior point. -/
theorem log_ratio_le (f : ℂ → ℂ) {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hnz : ∀ z ∈ ball (0 : ℂ) R, f z ≠ 0)
    (hMbound : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    Real.log (M/‖f z‖) ≤ (R+‖z‖)/(R-‖z‖)*Real.log (M/‖f 0‖) := by
  obtain ⟨G,hd,hG⟩ := exists_log_on_ball f hR hf hnz
  let V := fun w => (Real.log M : ℂ)-G w
  have hV (w : ℂ) (hw : w ∈ ball 0 R) : (V w).re = Real.log (M/‖f w‖) := by
    have h := congrArg (fun a : ℂ => Real.log ‖a‖) (hG w hw)
    simp only [Complex.norm_exp,Real.log_exp] at h
    simp only [V,Complex.sub_re,Complex.ofReal_re,h,
      Real.log_div hM.ne' (norm_pos_iff.mpr (hnz w hw)).ne']
  have hVp (w : ℂ) (hw : w ∈ ball 0 R) : 0 ≤ (V w).re := by
    rw [hV w hw]
    exact Real.log_nonneg ((le_div_iff₀ (norm_pos_iff.mpr (hnz w hw))).2
      (by simpa using hMbound w hw))
  have hb := PositiveRealDerivative.re_le_harnack V hR ((differentiableOn_const _).sub hd) hVp hz
  rwa [hV z hz,hV 0 (mem_ball_self hR)] at hb

/-- A center value at least 1/2 costs at most one extra bit in the logarithmic ratio. -/
theorem log_ratio_le_dyadic {M C : ℝ} {β : ℕ} (hM : 1 ≤ M) (hC : 1/2 ≤ C)
    (hβ : 2*M ≤ (2 : ℝ)^β) : Real.log (M/C) ≤ (β : ℝ)*Real.log 2 := by
  have hC₀ : 0 < C := (by norm_num : (0 : ℝ) < 1/2).trans_le hC
  have hquot : M/C ≤ 2*M := by
    apply (div_le_iff₀ hC₀).2
    nlinarith only [mul_nonneg (zero_le_one.trans hM) (sub_nonneg.2 hC)]
  have h := Real.log_le_log (div_pos (zero_lt_one.trans_le hM) hC₀) (hquot.trans hβ)
  rwa [Real.log_pow] at h

/-- A Harnack factor bounded by `k` turns a center estimate of `β` bits into
a lower bound of `2^(-k*β)` on the modulus. -/
theorem norm_lower_dyadic (f : ℂ → ℂ) {R M : ℝ} (k β : ℕ)
    (hR : 0 < R) (hM : 1 ≤ M) (hβ : 2*M ≤ (2 : ℝ)^β)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hnz : ∀ z ∈ ball (0 : ℂ) R, f z ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M)
    (hcenter : 1/2 ≤ ‖f 0‖)
    {z : ℂ} (hz : z ∈ ball 0 R)
    (hscale : (R+‖z‖)/(R-‖z‖) ≤ (k : ℝ)) :
    ((2 : ℝ)^(k*β))⁻¹ ≤ ‖f z‖ := by
  have hs : 0 ≤ (R+‖z‖)/(R-‖z‖) :=
    div_nonneg (add_nonneg hR.le (norm_nonneg _)) (sub_nonneg.2 (mem_ball_zero_iff.1 hz).le)
  have hb : Real.log (M/‖f z‖) ≤ (k : ℝ)*((β : ℝ)*Real.log 2) := calc
    _ ≤ (R+‖z‖)/(R-‖z‖)*Real.log (M/‖f 0‖) :=
      log_ratio_le f hR (zero_lt_one.trans_le hM) hf hnz hbound hz
    _ ≤ (R+‖z‖)/(R-‖z‖)*((β : ℝ)*Real.log 2) :=
      mul_le_mul_of_nonneg_left (log_ratio_le_dyadic hM hcenter hβ) hs
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have hz₀ := norm_pos_iff.mpr (hnz z hz)
  apply (Real.log_le_log_iff (by positivity) hz₀).1
  rw [Real.log_inv,Real.log_pow,Nat.cast_mul,mul_assoc]
  rw [Real.log_div (zero_lt_one.trans_le hM).ne' hz₀.ne'] at hb
  linarith only [hb,Real.log_nonneg hM]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeDiskMargin
