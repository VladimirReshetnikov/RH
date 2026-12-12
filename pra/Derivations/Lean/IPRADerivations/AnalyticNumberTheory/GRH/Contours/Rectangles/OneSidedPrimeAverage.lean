import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.OneSidedHorizontalError
import IPRADerivations.AnalyticNumberTheory.Perron.OneSidedPerronInversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# The Euler-line integral and the finite weighted prime-power sum

The kernel gives an integrable envelope on the entire Euler line.
Absolute convergence of the Dirichlet series at two pays for
termwise integration. A scalar Perron identity then gives the finite
sum with its exact ramp weights.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrimeAverage

open MeasureTheory Complex Set OneSidedHorizontalError
open scoped LSeries.notation ArithmeticFunction.vonMangoldt Interval

open OneSidedPerronInversion
  (eulerPoint eulerPoint_re eulerPoint_im eulerPoint_ne_zero eulerPoint_add_one_ne_zero)

private theorem continuous_eulerPoint : Continuous eulerPoint :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private theorem continuous_euler_cpow {x : ℝ} (hx : 0 < x) (k : ℂ) :
    Continuous (fun t => (x : ℂ)^(eulerPoint t+k)) := by
  simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx.ne')]
  exact Complex.continuous_exp.comp (continuous_const.mul (continuous_eulerPoint.add continuous_const))

private theorem continuous_euler_denominator :
    Continuous (fun t => eulerPoint t*(eulerPoint t+1)) :=
  continuous_eulerPoint.mul (continuous_eulerPoint.add continuous_const)

private theorem euler_denominator_lower (t : ℝ) :
    1+t^2 ≤ ‖eulerPoint t‖*‖eulerPoint t+1‖ := by
  have h₁ : ‖eulerPoint t‖^2 = 4+t^2 := by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; norm_num [pow_two]
  have h₂ : ‖eulerPoint t+1‖^2 = 9+t^2 := by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; norm_num [Complex.add_re,Complex.add_im,pow_two]
  exact (by linarith : 1+t^2 ≤ ‖eulerPoint t‖^2).trans (by
    rw [pow_two]; exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)) (norm_nonneg _))

/-- The scalar inverse kernel used in the ramp calculation. -/
noncomputable def inverseKernel (x t : ℝ) : ℂ :=
  (x : ℂ)^eulerPoint t/(eulerPoint t*(eulerPoint t+1))

theorem integrable_inverseKernel {x : ℝ} (hx : 0 < x) :
    Integrable (inverseKernel x) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (x^2))
    (((show Continuous (fun t => (x : ℂ)^eulerPoint t) by simpa using continuous_euler_cpow hx 0).div continuous_euler_denominator
      fun t => mul_ne_zero (eulerPoint_ne_zero t) (eulerPoint_add_one_ne_zero t)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [inverseKernel,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx,eulerPoint_re,Real.rpow_two,norm_mul,← _root_.div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (euler_denominator_lower t)

/-- The same smoothing kernel as in the horizontal error estimate is
absolutely integrable on the entire Euler line. -/
theorem integrable_euler_smoothingKernel {y Y h : ℝ} (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h) :
    Integrable (fun t => smoothingKernel y Y h (eulerPoint t)) := by
  let A := (Y^3+y^3)/h
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul A)
    ((((continuous_euler_cpow hY 1).sub (continuous_euler_cpow hy 1)).div
      ((continuous_const.mul continuous_eulerPoint).mul (continuous_eulerPoint.add continuous_const))
      fun t => mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hh.ne') (eulerPoint_ne_zero t))
        (eulerPoint_add_one_ne_zero t)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  let z := eulerPoint t
  have hnum : ‖(Y : ℂ)^(z+1)-(y : ℂ)^(z+1)‖ ≤ Y^3+y^3 := (norm_sub_le _ _).trans_eq (by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY,Complex.norm_cpow_eq_rpow_re_of_pos hy,
      show (z+1).re = 3 by norm_num [z,Complex.add_re] ]
    norm_num [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  rw [smoothingKernel,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,
    _root_.mul_assoc,← _root_.div_eq_mul_inv]
  exact ((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by dsimp [A]; ring)).trans
    (div_le_div_of_nonneg_left (by dsimp [A]; positivity) (by positivity) (euler_denominator_lower t))

private theorem continuous_euler_term (f : ℕ → ℂ) (n : ℕ) :
    Continuous (fun t => LSeries.term f (eulerPoint t) n) := by
  by_cases hn : n = 0
  · simpa [hn] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · simp_rw [LSeries.term_of_ne_zero hn]
    refine continuous_const.div ?_ (fun t => Complex.cpow_ne_zero_iff.2 (Or.inl (Nat.cast_ne_zero.2 hn)))
    simpa using
      continuous_euler_cpow (x := n) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) 0

/-- The coefficient-side interchange on the line of absolute convergence.
The proof also applies to Dirichlet series with general coefficients. -/
theorem euler_line_interchange (f : ℕ → ℂ) (hf : LSeriesSummable f 2)
    {K : ℝ → ℂ} (hK : Integrable K) :
    (∫ t : ℝ, K t * LSeries f (eulerPoint t)) =
      ∑' n : ℕ, ∫ t : ℝ, K t * LSeries.term f (eulerPoint t) n := by
  let F := fun n t => K t * LSeries.term f (eulerPoint t) n; let A := fun n => ‖LSeries.term f (2 : ℂ) n‖
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ = ‖K t‖*A n := by
    dsimp [F,A]; rw [norm_mul,LSeries.norm_term_eq,LSeries.norm_term_eq,eulerPoint_re]; norm_num
  simp_rw [show ∀ t : ℝ, K t * LSeries f (eulerPoint t) = ∑' n : ℕ, F n t from fun t => by rw [LSeries,← tsum_mul_left] ]
  exact (integral_tsum_of_summable_integral_norm
    (fun n => Integrable.mono' (hK.norm.mul_const (A n))
      (hK.aestronglyMeasurable.mul (continuous_euler_term f n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => (hnorm n t).le))
    (by change Summable fun n => ∫ t, ‖F n t‖; simp_rw [hnorm,integral_mul_const]; exact hf.norm.mul_left _)).symm

/-- A scalar coefficient gives the difference of two Perron kernels at
the ratios of the smoothing cutoffs to its index. -/
private theorem smoothing_mul_term (f : ℕ → ℂ) {y Y h : ℝ}
    (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    smoothingKernel y Y h (eulerPoint t)*LSeries.term f (eulerPoint t) n =
      (f n/(h : ℂ))*((Y : ℂ)*inverseKernel (Y/n) t - (y : ℂ)*inverseKernel (y/n) t) := by
  let z := eulerPoint t; let a : ℝ := n; have ha : 0 < a := Nat.cast_pos.2 hn
  have hfactor (b : ℝ) (hb : 0 < b) : (b : ℂ)^(z+1) = (b : ℂ)*((b/a : ℝ) : ℂ)^z*((n : ℕ) : ℂ)^z := by
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hb.ne'),Complex.cpow_one]
    have hmul := Complex.mul_cpow_ofReal_nonneg (div_nonneg hb.le ha.le) ha.le z
    rw [← Complex.ofReal_mul,div_mul_cancel₀ _ ha.ne'] at hmul
    rw [hmul]; simp only [a,Complex.ofReal_natCast]; ring
  unfold smoothingKernel inverseKernel; rw [LSeries.term_of_ne_zero hn.ne']
  change (((Y : ℂ)^(z+1)-(y : ℂ)^(z+1))/((h : ℂ)*z*(z+1)))*(f n/(n : ℂ)^z) =
    (f n/(h : ℂ))*((Y : ℂ)*(((Y/a : ℝ) : ℂ)^z/(z*(z+1))) - (y : ℂ)*(((y/a : ℝ) : ℂ)^z/(z*(z+1))))
  rw [hfactor Y hY,hfactor y hy]
  field_simp [Complex.cpow_ne_zero_iff.2 (Or.inl (Nat.cast_ne_zero.2 hn.ne')),
    Complex.ofReal_ne_zero.2 hh.ne',eulerPoint_ne_zero t,eulerPoint_add_one_ne_zero t]

private theorem cutoff_weight (b a : ℝ) (hb : 0 < b) :
    b * max 0 (1-1/(b/a)) = max 0 (b-a) := by
  by_cases ha : a = 0
  · simp [ha,hb.le]
  rw [show 1/(b/a) = a/b by field_simp,show 1-a/b = (b-a)/b by field_simp]
  by_cases h : 0 ≤ b-a
  · rw [max_eq_right (div_nonneg h hb.le),max_eq_right h]; field_simp
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (_root_.lt_of_not_ge h).le hb.le),
      max_eq_left (_root_.lt_of_not_ge h).le]; simp

/-- A single coefficient's integrated contribution in terms of the given
scalar inverse identity. -/
theorem integral_smoothing_mul_term (f : ℕ → ℂ) (hf₀ : f 0 = 0) {y Y h : ℝ} (hy : 0 < y) (hY : 0 < Y)
    (hh : 0 < h)
    (perron : ∀ x : ℝ, 0 < x → (∫ t : ℝ, inverseKernel x t) =
      ((2*Real.pi : ℝ) : ℂ)*((max 0 (1-1/x) : ℝ) : ℂ))
    (n : ℕ) :
    (∫ t : ℝ, smoothingKernel y Y h (eulerPoint t)*LSeries.term f (eulerPoint t) n) =
      ((2*Real.pi : ℝ) : ℂ)*(f n*((max 0 (Y-n)-max 0 (y-n) : ℝ) : ℂ))/(h : ℂ) := by
  by_cases hn : n = 0
  · subst n; simp [hf₀]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hA : 0 < Y/(n : ℝ) := div_pos hY hn'; have hB : 0 < y/(n : ℝ) := div_pos hy hn'
  simp_rw [smoothing_mul_term f hy hY hh (Nat.pos_of_ne_zero hn)]
  rw [integral_const_mul,integral_sub ((integrable_inverseKernel hA).const_mul (Y : ℂ))
      ((integrable_inverseKernel hB).const_mul (y : ℂ)),
    integral_const_mul,integral_const_mul,perron _ hA,perron _ hB,Complex.ofReal_sub,
    ← cutoff_weight Y n hY,← cutoff_weight y n hy]
  push_cast; ring

/-- The exact ramp-weighted prime-power sum before dividing by the
smoothing interval length. Terms beyond the upper cutoff vanish. -/
noncomputable def smoothedPrimeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (y Y : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (Y+1),
    χ n * ((Λ n : ℝ) : ℂ) * (((Y : ℝ)-n-max 0 ((y : ℝ)-n) : ℝ) : ℂ)

/-- Assuming the scalar Perron inverse formula, absolute convergence on
the Euler line yields the exact weighted average of prime-power steps. -/
theorem euler_smoothed_primeSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (y Y : ℕ) (hy : 0 < y) (hyY : y ≤ Y) {h : ℝ} (hh : 0 < h)
    (perron : ∀ x : ℝ, 0 < x → (∫ t : ℝ, inverseKernel x t) =
      ((2*Real.pi : ℝ) : ℂ)*((max 0 (1-1/x) : ℝ) : ℂ)) :
    (∫ t : ℝ, smoothingKernel y Y h (eulerPoint t) *
      (-deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t)))/
      ((2*Real.pi : ℝ) : ℂ) = smoothedPrimeSum χ y Y/(h : ℂ) := by
  let f : ℕ → ℂ := ↗χ * ↗Λ; let ramp := fun n : ℕ => ((max 0 ((Y : ℝ)-n)-max 0 ((y : ℝ)-n) : ℝ) : ℂ)
  let C := ((2*Real.pi : ℝ) : ℂ)
  have hy' : 0 < (y : ℝ) := Nat.cast_pos.2 hy; have hY' : 0 < (Y : ℝ) := Nat.cast_pos.2 (hy.trans_le hyY)
  have hyY' : (y : ℝ) ≤ Y := by exact_mod_cast hyY
  simp_rw [show ∀ t : ℝ, -deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t) = LSeries f (eulerPoint t) from
    fun t => by have hr : 1 < (eulerPoint t).re := by simp
                rw [χ.deriv_LFunction_eq_deriv_LSeries hr,χ.LFunction_eq_LSeries hr,← χ.LSeries_twist_vonMangoldt_eq hr] ]
  rw [euler_line_interchange f (χ.LSeriesSummable_twist_vonMangoldt (by norm_num)) (integrable_euler_smoothingKernel hy' hY' hh)]
  simp_rw [integral_smoothing_mul_term f (by change χ ((0 : ℕ) : ZMod q)*((Λ 0 : ℝ) : ℂ) = 0; simp) hy' hY' hh perron]
  rw [tsum_eq_sum (s := Finset.range (Y+1))]
  · rw [← Finset.sum_div,← Finset.mul_sum,
      show (∑ n ∈ Finset.range (Y+1), f n*ramp n) = smoothedPrimeSum χ y Y from
        Finset.sum_congr rfl fun n hn => by
          simp [ramp,f,max_eq_right (sub_nonneg.2 (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn) : (n : ℝ) ≤ Y))] ]
    field_simp [Complex.ofReal_ne_zero.2 (by positivity : (0 : ℝ) < 2 * Real.pi).ne',Complex.ofReal_ne_zero.2 hh.ne']
  · intro n hn
    have hnY : (Y : ℝ) ≤ n := by exact_mod_cast (Nat.le_succ Y).trans (Nat.le_of_not_gt fun h => hn (Finset.mem_range.2 h))
    simp [max_eq_left (sub_nonpos.2 (hyY'.trans hnY)),max_eq_left (sub_nonpos.2 hnY)]

/-- On the integration interval, this is the prime-power counting step
function with the character as coefficient. -/
noncomputable def finitePrimePowerStep {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y : ℕ) (v : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (Y+1), (Ici (n : ℝ)).indicator (fun _ => χ n * ((Λ n : ℝ) : ℂ)) v

private theorem intervalIntegral_step {y Y n : ℝ} (hyY : y ≤ Y) (hnY : n ≤ Y)
    (a : ℂ) :
    (∫ v : ℝ in y..Y, (Ici n).indicator (fun _ => a) v) =
      a * ((Y-n-max 0 (y-n) : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_of_le hyY,integral_indicator_const _ measurableSet_Ici,
    measureReal_restrict_apply measurableSet_Ici,measureReal_def,
    measure_congr (Ioi_ae_eq_Ici.symm.inter Filter.EventuallyEq.rfl),Set.inter_comm,Set.Ioc_inter_Ioi,
    Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.2 (max_le hyY hnY)),Complex.real_smul,
    show Y-max y n = Y-n-max 0 (y-n) by
      by_cases h : y ≤ n
      · rw [max_eq_right h,max_eq_left (sub_nonpos.2 h)]; ring
      · rw [max_eq_left (_root_.lt_of_not_ge h).le,max_eq_right (sub_nonneg.2 (_root_.lt_of_not_ge h).le)]; ring]
  ring

/-- Integrating the finite prime-power count produces the same exact
weights as the coefficient-side Perron calculation. -/
theorem integral_finitePrimePowerStep {q : ℕ} (χ : DirichletCharacter ℂ q) (y Y : ℕ)
    (hyY : y ≤ Y) :
    (∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep χ Y v) = smoothedPrimeSum χ y Y := by
  unfold finitePrimePowerStep smoothedPrimeSum
  rw [intervalIntegral.integral_finsetSum fun (n : ℕ) _ => intervalIntegrable_iff.2
    ((intervalIntegrable_const (c := χ n * ((Λ n : ℝ) : ℂ))).def'.indicator measurableSet_Ici)]
  exact Finset.sum_congr rfl fun n hn =>
    intervalIntegral_step (by exact_mod_cast hyY) (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)) _

/-- With the scalar Perron identity, the normalized Euler-line integral
equals the exact interval average of the finite prime-power count. -/
theorem euler_smoothed_stepAverage {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (y Y : ℕ) (hy : 0 < y) (hyY : y ≤ Y) {h : ℝ} (hh : 0 < h)
    (perron : ∀ x : ℝ, 0 < x → (∫ t : ℝ, inverseKernel x t) =
      ((2*Real.pi : ℝ) : ℂ)*((max 0 (1-1/x) : ℝ) : ℂ)) :
    (∫ t : ℝ, smoothingKernel y Y h (eulerPoint t) *
      (-deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t)))/
      ((2*Real.pi : ℝ) : ℂ) =
        (∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep χ Y v)/(h : ℂ) := by
  rw [euler_smoothed_primeSum χ y Y hy hyY hh perron,integral_finitePrimePowerStep χ y Y hyY]

private theorem inverseKernel_integral (x : ℝ) (hx : 0 < x) :
    (∫ t : ℝ, inverseKernel x t) = ((2*Real.pi : ℝ) : ℂ)*((max 0 (1-1/x) : ℝ) : ℂ) := by
  simpa only [inverseKernel,Complex.ofReal_mul,Complex.ofReal_ofNat] using
    OneSidedPerronInversion.perron_inverse x hx

/-- Exact ramp-weighted prime-power sum from the normalized Euler-line integral. -/
theorem euler_smoothed_primeSum_exact {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (y Y : ℕ) (hy : 0 < y) (hyY : y ≤ Y) {h : ℝ} (hh : 0 < h) :
    (∫ t : ℝ, smoothingKernel y Y h (eulerPoint t) *
      (-deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t)))/
      ((2*Real.pi : ℝ) : ℂ) = smoothedPrimeSum χ y Y/(h : ℂ) :=
  euler_smoothed_primeSum χ y Y hy hyY hh inverseKernel_integral

/-- Exact smoothing identity for the report's prime-power average. -/
theorem euler_smoothed_stepAverage_exact {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (y Y : ℕ) (hy : 0 < y) (hyY : y ≤ Y) {h : ℝ} (hh : 0 < h) :
    (∫ t : ℝ, smoothingKernel y Y h (eulerPoint t) *
      (-deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t)))/
      ((2*Real.pi : ℝ) : ℂ) =
        (∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep χ Y v)/(h : ℂ) :=
  euler_smoothed_stepAverage χ y Y hy hyY hh inverseKernel_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrimeAverage
