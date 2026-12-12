import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.OneSidedHorizontalError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour

/-!
# Smoothing-kernel estimates on the report's height bins

The integral of powers gives the low-height bound. Estimating both
endpoint powers gives the inverse-square bound on the high bins.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedKernelBins

open Set MeasureTheory OneSidedHorizontalError
open QuarticTaylorContour (weight bottom)
open scoped Interval

private theorem smoothing_ratio {y h : ℝ} (hy : 100 ≤ y) (hh : 0 < h)
    (hsmall : h ≤ (11/10)*Real.sqrt y) :
    1 ≤ (y+h)/y ∧ (y+h)/y ≤ 9/8 := by
  have hy0 : 0 < y := by linarith
  have hr : (10 : ℝ) ≤ Real.sqrt y := by
    simpa only [show (100 : ℝ) = (10 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] using Real.sqrt_le_sqrt hy
  have hs : h ≤ y/8 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show (11/10 : ℝ) ≤ Real.sqrt y/8 by linarith) (Real.sqrt_nonneg y),
      hsmall, Real.sq_sqrt hy0.le]
  exact ⟨(le_div_iff₀ hy0).2 (by linarith), (div_le_iff₀ hy0).2 (by linarith)⟩

/-- The original endpoint power ratio has strict slack throughout the
report's range of exponents. -/
theorem smoothing_ratio_rpow_lt_two {y h a : ℝ} (hy : 100 ≤ y) (hh : 0 < h)
    (hsmall : h ≤ (11/10)*Real.sqrt y) (ha : a ≤ 2) :
    ((y+h)/y)^a < 2 := by
  have hr := smoothing_ratio hy hh hsmall
  calc
    _ ≤ ((y+h)/y)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr.1 ha
    _ ≤ (9/8 : ℝ)^(2 : ℝ) := Real.rpow_le_rpow (by positivity) hr.2 (by norm_num)
    _ < _ := by rw [Real.rpow_two]; norm_num

theorem smoothing_endpoint_rpow_le {y h a : ℝ} (hy : 100 ≤ y) (hh : 0 < h)
    (hsmall : h ≤ (11/10)*Real.sqrt y) (ha : a ≤ 2) :
    (y+h)^a ≤ 2*y^a := by
  have hy0 : 0 < y := by linarith
  rw [show (y+h)^a = ((y+h)/y)^a*y^a by rw [← Real.mul_rpow (by positivity) hy0.le, div_mul_cancel₀ _ hy0.ne'] ]
  exact mul_le_mul_of_nonneg_right (smoothing_ratio_rpow_lt_two hy hh hsmall ha).le (Real.rpow_nonneg hy0.le _)

private theorem re_lower_norm {z : ℂ} (hr : 1/4 ≤ z.re) :
    (1/4 : ℝ) ≤ ‖z‖ ∧ 0 < ‖z+1‖ :=
  ⟨hr.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z)),
   by have hp := (le_abs_self (z+1).re).trans (Complex.abs_re_le_norm (z+1)); rw [Complex.add_re, Complex.one_re] at hp; linarith⟩

/-- The integrated form of the smoothing kernel pays the inverse first
power of the distance from zero. -/
theorem norm_smoothingKernel_le_first {y h : ℝ} {z : ℂ}
    (hy : 100 ≤ y) (hh : 0 < h) (hsmall : h ≤ (11/10)*Real.sqrt y)
    (hre : 1/4 ≤ z.re) (hre' : z.re ≤ 9/16) :
    ‖smoothingKernel y (y+h) h z‖ ≤ 2*y^z.re/‖z‖ := by
  have hy0 : 0 < y := by linarith
  have hI : ‖∫ v : ℝ in y..(y+h), (v : ℂ)^z‖ ≤ 2*y^z.re*h := by
    simpa [abs_of_pos hh] using intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := y+h)
      (C := 2*y^z.re) (f := fun v : ℝ => (v : ℂ)^z) fun v hv => by
        rw [uIoc_of_le (by linarith)] at hv
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hy0.trans hv.1)]
        exact (Real.rpow_le_rpow (hy0.trans hv.1).le hv.2 (by linarith)).trans
          (smoothing_endpoint_rpow_le hy hh hsmall (by linarith))
  have hz : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 1/4).trans_le (re_lower_norm hre).1
  rw [show smoothingKernel y (y+h) h z = (∫ v : ℝ in y..(y+h), (v : ℂ)^z)/((h : ℂ)*z) by
      rw [smoothingKernel, integral_cpow (Or.inl (show -1 < z.re by linarith)), _root_.div_div, _root_.mul_comm (z+1) _],
    norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  exact (div_le_div_of_nonneg_right hI (by positivity)).trans_eq (by field_simp)

/-- Bounding the endpoint powers separately pays both pole distances and
makes the height dependence inverse square. -/
theorem norm_smoothingKernel_le_second {y h : ℝ} {z : ℂ} (H : ℕ)
    (hy : 100 ≤ y) (hh : 0 < h) (hsmall : h ≤ (11/10)*Real.sqrt y)
    (hH : y ≤ h*(H : ℝ)) (hre : 1/4 ≤ z.re) (hre' : z.re ≤ 9/16) :
    ‖smoothingKernel y (y+h) h z‖ ≤ 4*(H : ℝ)*y^z.re/(‖z‖*‖z+1‖) := by
  have hy0 : 0 < y := by linarith
  have hp : y^(z+1).re = y^z.re*y := by rw [Complex.add_re, Complex.one_re, Real.rpow_add_one hy0.ne']
  have hpow : 0 ≤ y^z.re := Real.rpow_nonneg hy0.le _
  have hnum : ‖((y+h : ℝ) : ℂ)^(z+1)-(y : ℂ)^(z+1)‖ ≤ 4*h*(H : ℝ)*y^z.re := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_cpow_eq_rpow_re_of_pos hy0, hp]
    have hsum := smoothing_endpoint_rpow_le hy hh hsmall (show (z+1).re ≤ 2 by rw [Complex.add_re, Complex.one_re]; linarith)
    rw [hp] at hsum
    linarith only [hsum, mul_le_mul_of_nonneg_left hH hpow, mul_nonneg hpow hy0.le]
  have hz : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 1/4).trans_le (re_lower_norm hre).1
  have hz1 := (re_lower_norm hre).2
  rw [smoothingKernel, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp)

private theorem weight_nonneg (H j : ℕ) : 0 ≤ weight H j := by
  unfold weight; split <;> [norm_num; split <;> positivity]

/-- The exact three-branch unit-bin weight used in the report bounds the
kernel at either sign of the ordinate. -/
theorem norm_smoothingKernel_le_weight {y h : ℝ} {z : ℂ} (H j : ℕ)
    (hy : 100 ≤ y) (hh : 0 < h) (hsmall : h ≤ (11/10)*Real.sqrt y)
    (hH : y ≤ h*(H : ℝ)) (hre : 1/4 ≤ z.re) (hre' : z.re ≤ 9/16)
    (hj : (j : ℝ) ≤ |z.im|) :
    ‖smoothingKernel y (y+h) h z‖ ≤ y^z.re * weight H j := by
  have hy0 : 0 < y := by linarith
  have hpow : 0 ≤ y^z.re := Real.rpow_nonneg hy0.le _
  have hzQ := (re_lower_norm hre).1
  have hz : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 1/4).trans_le hzQ
  have hjz := hj.trans (Complex.abs_im_le_norm z)
  have hjz1 := hj.trans (by simpa using Complex.abs_im_le_norm (z+1))
  by_cases hzero : j = 0
  · rw [weight, if_pos hzero]
    exact (norm_smoothingKernel_le_first hy hh hsmall hre hre').trans
      ((div_le_iff₀ hz).2 (by linarith only [mul_le_mul_of_nonneg_left hzQ (show 0 ≤ y^z.re*8 by positivity)]))
  have hj0 : 0 < (j : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hzero)
  by_cases hjH : j < H
  · rw [weight, if_neg hzero, if_pos hjH]
    exact ((norm_smoothingKernel_le_first hy hh hsmall hre hre').trans
      (div_le_div_of_nonneg_left (by positivity) hj0 hjz)).trans_eq (by ring)
  · rw [weight, if_neg hzero, if_neg hjH]
    exact ((norm_smoothingKernel_le_second H hy hh hsmall hH hre hre').trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (show (j : ℝ)^2 ≤ ‖z‖*‖z+1‖ by rw [pow_two]; exact mul_le_mul hjz hjz1 hj0.le hz.le))).trans_eq (by ring)

/-- The left-side version at the signed report bin. -/
theorem norm_smoothingKernel_left_bin {y h c t : ℝ} (H : ℕ) (b : ℕ × Bool)
    (hy : 100 ≤ y) (hh : 0 < h) (hsmall : h ≤ (11/10)*Real.sqrt y)
    (hH : y ≤ h*(H : ℝ)) (hc : c ∈ Icc (1/4) (3/8)) (ht : t ∈ Icc (bottom b) (bottom b+1)) :
    ‖smoothingKernel y (y+h) h ⟨c,t⟩‖ ≤ y^(3/8 : ℝ)*weight H b.1 := by
  have hb : (b.1 : ℝ) ≤ |t| := by
    cases h : b.2
    · exact (show (b.1 : ℝ) ≤ -t by have := ht.2; simp [bottom, h] at this; linarith).trans (neg_le_abs t)
    · exact (show (b.1 : ℝ) ≤ t by simpa [bottom, h] using ht.1).trans (le_abs_self t)
  exact (norm_smoothingKernel_le_weight H b.1 hy hh hsmall hH (z := ⟨c,t⟩) hc.1 (hc.2.trans (by norm_num)) hb).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hc.2) (weight_nonneg _ _))

private theorem two_rpow_sixteenth_lt :
    (2 : ℝ)^(1/16 : ℝ) < 9/8 := by
  apply (Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (show 0 < (16 : ℝ) by norm_num)).1
  rw [← Real.rpow_mul (by norm_num), show (1/16 : ℝ)*16 = 1 by norm_num, Real.rpow_one,
    show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- The dyadic report bound converts the cutoff real part into a
square-root residue weight with the original factor (9/8). -/
theorem residue_rpow_le {y σ : ℝ} (L : ℕ) (hL : 0 < L)
    (hy : 1 ≤ y) (hdyadic : y ≤ (2 : ℝ)^L) (hσ : σ ≤ 1/2+1/(16*(L : ℝ))) :
    y^σ ≤ (9/8)*Real.sqrt y := by
  have hy0 : 0 < y := by linarith
  let a := 1/(16*(L : ℝ))
  have hpow := Real.rpow_le_rpow hy0.le hdyadic (by dsimp [a]; positivity : 0 ≤ a)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (L : ℝ)*a = 1/16 by dsimp [a]; have : 0 < (L : ℝ) := Nat.cast_pos.2 hL; field_simp] at hpow
  calc
    _ ≤ y^(1/2+a) := Real.rpow_le_rpow_of_exponent_le hy hσ
    _ = Real.sqrt y*y^a := by rw [Real.rpow_add hy0, Real.sqrt_eq_rpow]
    _ ≤ Real.sqrt y*(9/8) := mul_le_mul_of_nonneg_left (hpow.trans two_rpow_sixteenth_lt.le) (Real.sqrt_nonneg y)
    _ = _ := by ring

/-- The residue-side bin bound at the report's right cutoff. -/
theorem norm_smoothingKernel_residue_bin {y h : ℝ} {z : ℂ} (H j L : ℕ)
    (hy : 100 ≤ y) (hh : 0 < h) (hsmall : h ≤ (11/10)*Real.sqrt y)
    (hH : y ≤ h*(H : ℝ)) (hL : 0 < L) (hdyadic : y ≤ (2 : ℝ)^L)
    (hre : 1/4 ≤ z.re) (hcut : z.re ≤ 1/2+1/(16*(L : ℝ)))
    (hj : (j : ℝ) ≤ |z.im|) :
    ‖smoothingKernel y (y+h) h z‖ ≤ ((9/8)*Real.sqrt y)*weight H j := by
  have hinv : (1 : ℝ)/(16*(L : ℝ)) ≤ 1/16 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [show (1 : ℝ) ≤ L by exact_mod_cast hL])
  exact (norm_smoothingKernel_le_weight H j hy hh hsmall hH hre (by linarith) hj).trans
    (mul_le_mul_of_nonneg_right (residue_rpow_le L hL (by linarith) hdyadic hcut) (weight_nonneg _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedKernelBins
