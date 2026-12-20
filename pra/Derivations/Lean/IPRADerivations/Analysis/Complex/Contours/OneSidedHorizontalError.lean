import IPRADerivations.Analysis.Complex.Contours.OneSidedLocalMajorant
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Kernel and error budget for the one-sided horizontal edges
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalError

open MeasureTheory Set OneSidedSplitPolynomial OneSidedLocalMajorant
open scoped Interval

/-- Smoothing kernel for averaging the prime-power count from (y) to (Y). -/
noncomputable def smoothingKernel (y Y h : ℝ) (z : ℂ) : ℂ :=
  (((Y : ℂ)^(z+1))-((y : ℂ)^(z+1)))/((h : ℂ)*z*(z+1))

/-- The kernel is holomorphic away from its two denominator poles. -/
theorem differentiableAt_smoothingKernel {y Y h : ℝ} (hy : y ≠ 0) (hY : Y ≠ 0) (hh : h ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (hz₁ : z+1 ≠ 0) :
    DifferentiableAt ℂ (smoothingKernel y Y h) z := by
  have hpow (x : ℝ) (hx : x ≠ 0) : Differentiable ℂ (fun w : ℂ => (x : ℂ)^(w+1)) :=
    (differentiable_id.add_const (1 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx))
  have hden : Differentiable ℂ (fun w : ℂ => (h : ℂ)*w*(w+1)) :=
    ((differentiable_const (h : ℂ)).mul differentiable_id).mul
      (differentiable_id.add_const (1 : ℂ))
  exact (((hpow Y hY).sub (hpow y hy)) z).div (hden z)
    (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hh) hz) hz₁)

/-- The open right half-plane avoids both denominator poles. -/
theorem smoothingKernel_right (y Y h : ℝ) (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h) :
    DifferentiableOn ℂ (smoothingKernel y Y h) {z : ℂ | 0 < z.re} := by
  intro z hz
  change 0 < z.re at hz
  have hz₁ : 0 < (z+1).re := by rw [Complex.add_re, Complex.one_re]; exact add_pos hz zero_lt_one
  exact (differentiableAt_smoothingKernel hy.ne' hY.ne' hh.ne'
    (Complex.ne_zero_of_re_pos hz) (Complex.ne_zero_of_re_pos hz₁)).differentiableWithinAt

/-- Averaging powers on a positive interval costs at most the power at
the upper endpoint when the exponent has nonnegative real part. -/
theorem norm_smoothingKernel_le_endpoint {y h : ℝ} (hy : 0 < y) (hh : 0 < h)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖smoothingKernel y (y+h) h z‖ ≤ (y+h)^z.re / ‖z‖ := by
  have hI : ‖∫ v : ℝ in y..(y+h), (v : ℂ)^z‖ ≤ (y+h)^z.re*h := by
    simpa [abs_of_pos hh] using intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := y+h)
      (C := (y+h)^z.re) (f := fun v : ℝ => (v : ℂ)^z) fun v hv => by
        rw [uIoc_of_le (le_add_of_nonneg_right hh.le)] at hv
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hy.trans hv.1)]
        exact Real.rpow_le_rpow (hy.trans hv.1).le hv.2 hz
  rw [show smoothingKernel y (y+h) h z = (∫ v : ℝ in y..(y+h), (v : ℂ)^z)/((h : ℂ)*z) by
      rw [smoothingKernel, integral_cpow (Or.inl (show -1 < z.re by linarith)),
        _root_.div_div, _root_.mul_comm (z+1) _],
    norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  refine (div_le_div_of_nonneg_right hI (by positivity)).trans_eq ?_
  rw [← _root_.div_div, mul_div_cancel_right₀ _ hh.ne']

/-- On the vertical line of real part two, the kernel is bounded by the
square of the upper endpoint, uniformly in the height. -/
theorem norm_smoothingKernel_le_right {y Y h : ℝ} (hy : 0 < y) (hh : 0 < h) (hY : Y = y+h)
    {z : ℂ} (hz : z.re = 2) : ‖smoothingKernel y Y h z‖ ≤ Y^2 := by
  subst Y
  have h₁ : 1 ≤ z.re := by rw [hz]; norm_num
  have hn := h₁.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  refine (norm_smoothingKernel_le_endpoint hy hh (zero_le_one.trans h₁)).trans ?_
  rw [hz, Real.rpow_two]
  exact div_le_self (sq_nonneg _) hn

/-- The numerator powers grow at most cubically throughout the half-plane. -/
theorem norm_power_le_cube {N : ℝ} (hN : 1 ≤ N) {z : ℂ} (hz : z.re ≤ 2) :
    ‖(N : ℂ)^(z+1)‖ ≤ N^3 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hN)]
  exact (Real.rpow_le_rpow_of_exponent_le hN
    (show (z+1).re ≤ (3 : ℕ) by rw [Complex.add_re, Complex.one_re]; norm_num; linarith)).trans_eq
    (Real.rpow_natCast _ 3)

/-- Bounding the two denominator distances separately works on either
side of the real axis, including at the endpoint of a horizontal edge. -/
theorem norm_smoothingKernel_le_of_clearance {y Y h J : ℝ}
    (hy : 1 ≤ y) (hY : 1 ≤ Y) (hh : 0 ≤ h) (hJ : 0 < J)
    {z : ℂ} (hz : z.re ≤ 2) (h₀ : J ≤ ‖z‖) (h₁ : J ≤ ‖z+1‖) :
    ‖smoothingKernel y Y h z‖ ≤ (Y^3+y^3)/(h*J^2) := by
  rcases hh.eq_or_lt with heq | hh
  · simp [← heq, smoothingKernel]
  have hnum := (norm_sub_le _ _).trans (add_le_add (norm_power_le_cube hY hz) (norm_power_le_cube hy hz))
  rw [smoothingKernel, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
    _root_.mul_assoc, pow_two]
  exact div_le_div₀ (by positivity) hnum (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul h₀ h₁ hJ.le (norm_nonneg _)) hh.le)

/-- The same bound applies to either horizontal edge and to every
point of the right line beyond the chosen height. -/
theorem norm_smoothingKernel_le {y Y h J : ℝ} (hy : 1 ≤ y) (hyY : y ≤ Y)
    (hh : 0 < h) (hJ : 0 < J) {z : ℂ}
    (hzHigh : z.re ≤ 2) (hzIm : J ≤ |z.im|) :
    ‖smoothingKernel y Y h z‖ ≤ 2*Y^3/(h*J^2) := by
  refine (norm_smoothingKernel_le_of_clearance hy (hy.trans hyY) hh.le hJ hzHigh
    (hzIm.trans (Complex.abs_im_le_norm z))
    (hzIm.trans (by simpa using Complex.abs_im_le_norm (z+1)))).trans ?_
  rw [two_mul]
  gcongr

/-- Coarse logarithmic majorant used to pay for the horizontal displacement
and for the tails with the same report height. -/
theorem report_charge_le_sqrt {q J : ℝ} (hq : 1 ≤ q) (hJ : 1 ≤ J) :
    Real.log (1600*q*(J+8)^2) ≤ (q+20)*Real.sqrt J := by
  have hq0 : 0 < q := by linarith
  have hJ0 : 0 < J := by linarith
  have hlog2 := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  have hlarge : Real.log 1600 ≤ 11 := by
    have h := Real.log_le_log (by norm_num) (show (1600 : ℝ) ≤ (2 : ℝ)^11 by norm_num)
    rw [Real.log_pow] at h; norm_num at h; linarith
  have h16 : Real.log 16 ≤ 4 := by
    rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num; linarith
  have hJ8 := Real.log_le_log (show 0 < J+8 by linarith) (show J+8 ≤ 16*J by linarith)
  rw [Real.log_mul (by norm_num) hJ0.ne'] at hJ8
  have hlogJ : Real.log J ≤ 2*(Real.sqrt J-1) := by
    linarith [Real.log_sqrt hJ0.le, Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hJ0)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hq0.ne', Real.log_pow]
  push_cast
  nlinarith only [hlarge, h16, hJ8, Real.one_le_sqrt.2 hJ, hlogJ, Real.log_le_sub_one_of_pos hq0,
    mul_nonneg (show 0 ≤ q+16 by linarith) (show 0 ≤ Real.sqrt J-1 by linarith [Real.one_le_sqrt.2 hJ])]

/-- The height in the report pays for both full-width horizontal norms,
even after reserving the sum of the two Euler-line scalar tail bounds. -/
theorem horizontal_error_budget {q J Y h : ℝ} (hq : 1 ≤ q) (hJ : 1 ≤ J)
    (hY : 1 ≤ Y) (hh : 1 ≤ h)
    (hheight : 10^6*(q+20)^2*(Y+1)^3 ≤ J) :
    (2*Y^3/(h*J^2)) * (7200*Real.log (1600*q*(J+8)^2))
      + 8*Y^3/(h*J) < 1 := by
  have hJ0 : 0 < J := by linarith
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := by linarith
  have hmain : (2*Y^3/(h*J^2)) * (7200*Real.log (1600*q*(J+8)^2)) ≤ 14400*(q+20)*Y^3/(h*J) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((report_charge_le_sqrt hq hJ).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.2 (Or.inr hJ)) (by linarith)))
      (by norm_num : (0 : ℝ) ≤ 7200)) (by positivity)).trans_eq (by field_simp; ring)
  refine (add_le_add hmain le_rfl).trans_lt ?_
  rw [← add_div]
  apply (div_lt_iff₀ (by positivity)).2
  calc
    _ = (14400*(q+20)+8)*Y^3 := by ring
    _ < (10^6*(q+20)^2)*Y^3 := mul_lt_mul_of_pos_right
      (by nlinarith only [hq, mul_nonneg (show 0 ≤ q+20 by linarith) (show 0 ≤ q+19 by linarith)]) (by positivity)
    _ ≤ (10^6*(q+20)^2)*(Y+1)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY0.le (by linarith) _) (by positivity)
    _ ≤ J := hheight
    _ ≤ 1*(h*J) := by simpa only [_root_.one_mul] using mul_le_mul_of_nonneg_right hh hJ0.le

private theorem continuous_smoothingKernel_comp {y Y h : ℝ} (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h)
    {w : ℝ → ℂ} (hw : Continuous w) (h0 : ∀ x, w x ≠ 0) (h1 : ∀ x, w x+1 ≠ 0) :
    Continuous (fun x => smoothingKernel y Y h (w x)) :=
  continuous_iff_continuousAt.2 fun x =>
    (differentiableAt_smoothingKernel hy.ne' hY.ne' hh.ne' (h0 x) (h1 x)).continuousAt.comp
      hw.continuousAt

theorem norm_weighted_horizontal_le {y Y h J t c : ℝ}
    (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 0 < h) (hJ : 0 < J) (ht : J ≤ |t|)
    (hclo : 1/4 ≤ c) (hchi : c ≤ 2) (F : ℝ → ℂ) (hF : Continuous F) :
    ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,t⟩ * F x‖ ≤
      (2*Y^3/(h*J^2))*(∫ x : ℝ in (1/4)..2, ‖F x‖) := by
  let C := 2*Y^3/(h*J^2)
  have ht0 : t ≠ 0 := abs_pos.1 (hJ.trans_le ht)
  have hK : Continuous (fun x : ℝ => smoothingKernel y Y h ⟨x,t⟩) :=
    continuous_smoothingKernel_comp (by linarith) (by linarith) hh
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))
      (fun _ h => ht0 (congrArg Complex.im h))
      (fun _ h => ht0 (by simpa using congrArg Complex.im h))
  refine (intervalIntegral.norm_integral_le_integral_norm hchi).trans ?_
  have hloc : (∫ x : ℝ in c..2, ‖smoothingKernel y Y h ⟨x,t⟩ * F x‖) ≤ C * ∫ x : ℝ in c..2, ‖F x‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hchi ((hK.mul hF).norm.intervalIntegrable _ _)
      ((continuous_const.mul hF.norm).intervalIntegrable _ _) fun x hx => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_smoothingKernel_le hy hyY hh hJ (z := ⟨x,t⟩) hx.2 ht) (norm_nonneg _)
  exact hloc.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval hclo hchi le_rfl
    (Filter.Eventually.of_forall fun x => norm_nonneg (F x)) (hF.norm.intervalIntegrable _ _))
    (by
      have : 0 < Y := by linarith
      dsimp [C]; positivity))

/-- One Euler-line tail, parameterized by positive distance from the real line.
The supplied function can be the (signed) logarithmic derivative on either
half of the line. -/
theorem euler_tail_le {y Y h T : ℝ} (hy : 1 ≤ y) (hyY : y ≤ Y)
    (hh : 0 < h) (hT : 0 < T) (sgn : ℝ) (hsgn : |sgn| = 1)
    (F : ℝ → ℂ) (hF : ContinuousOn F (Ioi T)) (hFn : ∀ t ∈ Ioi T, ‖F t‖ ≤ 2) :
    ‖∫ t in Ioi T, smoothingKernel y Y h ⟨2,sgn*t⟩ * F t‖ ≤ 4*Y^3/(h*T) := by
  let w := fun t : ℝ => (⟨2,sgn*t⟩ : ℂ)
  let C := 4*Y^3/h
  have hY0 : 0 < Y := by linarith
  have hK : Continuous (fun t => smoothingKernel y Y h (w t)) :=
    continuous_smoothingKernel_comp (by linarith) hY0 hh
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk (continuous_const.mul continuous_id)))
      (fun _ hz => by have := congrArg Complex.re hz; norm_num [w] at this)
      (fun _ hz => by have := congrArg Complex.re hz; norm_num [w, Complex.add_re] at this)
  have hm : IntegrableOn (fun t => C*t ^ (-2 : ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul C
  have hb (t : ℝ) (ht : t ∈ Ioi T) :
      ‖smoothingKernel y Y h (w t) * F t‖ ≤ C*t ^ (-2 : ℝ) := by
    have ht0 := hT.trans (mem_Ioi.1 ht)
    rw [norm_mul]
    refine (mul_le_mul (norm_smoothingKernel_le hy hyY hh ht0 (z := w t) (by rfl)
      (by rw [show (w t).im = sgn*t from rfl, abs_mul, hsgn, _root_.one_mul, abs_of_pos ht0]))
      (hFn t ht) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg ht0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    dsimp [C]; field_simp; ring
  have hI : IntegrableOn (fun t => smoothingKernel y Y h (w t)*F t) (Ioi T) :=
    Integrable.mono' hm ((hK.continuousOn.mul hF).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono hb)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hI.norm hm ((ae_restrict_mem measurableSet_Ioi).mono hb)).trans_eq ?_)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT]
  simp only [show (-2 : ℝ)+1 = -1 by norm_num, Real.rpow_neg_one, div_neg, div_one, neg_neg]
  dsimp [C]; ring

private theorem continuous_phi_horizontal {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (leading δ : ℂ) (hL : leading ≠ 0) (t : ℝ) (ht : t ≠ 0)
    (hsep : ∀ i ∈ s, t ≠ (α i).im) :
    Continuous (fun x : ℝ => phi s α leading δ ⟨x,t⟩) := by
  let w := fun x : ℝ => (⟨x,t⟩ : ℂ)
  have hw : Continuous w :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hno (x : ℝ) (i : ι) (hi : i ∈ s) : w x ≠ α i := fun he => hsep i hi (congrArg Complex.im he)
  change Continuous (fun x => phi s α leading δ (w x))
  simp_rw [show ∀ x, phi s α leading δ (w x) = -(∑ i ∈ s, (w x-α i)⁻¹)+δ/(w x-1) from
    fun x => by rw [phi, split_logDeriv _ _ _ _ hL (hno x)] ]
  exact (continuous_finsetSum s fun i hi =>
    (hw.sub continuous_const).inv₀ (fun x => sub_ne_zero.2 (hno x i hi))).neg.add
      (continuous_const.div (hw.sub continuous_const) fun _ he => ht (congrArg Complex.im (sub_eq_zero.1 he)))

/-- The selected horizontal logarithmic derivative norms, together with the
two scalar Euler tail allowances, pay less than one at the report height. -/
theorem split_horizontal_error {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (leading δ : ℂ) (hL : leading ≠ 0) {q J T y Y h c : ℝ}
    (hq : 1 ≤ q) (hJ : 1 ≤ J) (hT : J ≤ T) (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 1 ≤ h)
    (hclo : 1/4 ≤ c) (hchi : c ≤ 2)
    (hheight : 10^6*(q+20)^2*(Y+1)^3 ≤ J)
    (hsep : ∀ i ∈ s, T ≠ (α i).im ∧ -T ≠ (α i).im)
    (hnorm : (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,T⟩‖) +
        (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,-T⟩‖) ≤
      7200*Real.log (1600*q*(J+8)^2)) :
    ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,T⟩ * phi s α leading δ ⟨x,T⟩‖ +
      ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,-T⟩ * phi s α leading δ ⟨x,-T⟩‖ +
      8*Y^3/(h*J) < 1 := by
  have hJ0 : 0 < J := by linarith
  have hT0 := hJ0.trans_le hT
  have hTop : J ≤ |T| := by rwa [abs_of_pos hT0]
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := by linarith
  have hhoriz := add_le_add
    (norm_weighted_horizontal_le hy hyY hh0 hJ0 hTop hclo hchi _
      (continuous_phi_horizontal s α leading δ hL T hT0.ne' (fun i hi => (hsep i hi).1)))
    (norm_weighted_horizontal_le hy hyY hh0 hJ0 (by rwa [abs_neg]) hclo hchi _
      (continuous_phi_horizontal s α leading δ hL (-T) (neg_ne_zero.2 hT0.ne') (fun i hi => (hsep i hi).2)))
  rw [← _root_.mul_add] at hhoriz
  exact (add_le_add (hhoriz.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))) le_rfl).trans_lt
    (horizontal_error_budget hq hJ (hy.trans hyY) hh hheight)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalError
