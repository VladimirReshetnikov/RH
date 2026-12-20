import IPRADerivations.Analysis.Complex.Contours.OneSidedHorizontalError
import IPRADerivations.AnalyticNumberTheory.Perron.OneSidedPerronInversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# The Euler-line integral and the finite weighted prime-power sum

The kernel gives an integrable envelope on the entire Euler line.
Absolute convergence of the Dirichlet series at two justifies
termwise integration. A scalar Perron identity then gives the finite
sum with its exact ramp weights.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrimeAverage

open MeasureTheory Complex Set OneSidedHorizontalError
open scoped LSeries.notation ArithmeticFunction.vonMangoldt Interval

open OneSidedPerronInversion
  (eulerPoint eulerPoint_re eulerPoint_ne_zero eulerPoint_add_one_ne_zero continuous_eulerPoint)

/-- Integrate a uniformly bounded discrepancy against the smoothing
kernel on a finite segment of the Euler line. -/
theorem norm_euler_weighted_integral_le {y Y h T ε : ℝ} (hy : 0 < y) (hh : 0 < h)
    (hY : Y = y+h) (hT : 0 ≤ T) (F : ℝ → ℂ) (hF : ∀ t, |t| ≤ T → ‖F t‖ ≤ ε) :
    ‖∫ t in -T..T, F t * smoothingKernel y Y h (eulerPoint t)‖ ≤ ε*Y^2*(2*T) := by
  have hpoint (t : ℝ) (ht : t ∈ Ι (-T) T) :
      ‖F t * smoothingKernel y Y h (eulerPoint t)‖ ≤ ε*Y^2 := by
    rw [uIoc_of_le (neg_le_self hT)] at ht
    have htF := hF t (abs_le.2 ⟨ht.1.le, ht.2⟩)
    rw [norm_mul]
    exact mul_le_mul htF (norm_smoothingKernel_le_right hy hh hY (eulerPoint_re t))
      (norm_nonneg _) ((norm_nonneg _).trans htF)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpoint).trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.2 (neg_le_self hT)), sub_neg_eq_add, two_mul]

/-- The scalar inverse kernel used in the ramp calculation. -/
noncomputable def inverseKernel (x t : ℝ) : ℂ :=
  (x : ℂ)^eulerPoint t/(eulerPoint t*(eulerPoint t+1))

theorem integrable_inverseKernel {x : ℝ} (hx : 0 < x) :
    Integrable (inverseKernel x) :=
  OneSidedPerronInversion.integrable_perron x hx

private theorem inverseKernel_integral (x : ℝ) (hx : 0 < x) :
    (∫ t : ℝ, inverseKernel x t) = ((2*Real.pi : ℝ) : ℂ)*((max 0 (1-1/x) : ℝ) : ℂ) := by
  simpa only [inverseKernel,Complex.ofReal_mul,Complex.ofReal_ofNat] using
    OneSidedPerronInversion.perron_inverse x hx

private theorem continuous_euler_term (f : ℕ → ℂ) (n : ℕ) :
    Continuous (fun t => LSeries.term f (eulerPoint t) n) := by
  by_cases hn : n = 0
  · simpa [hn] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · simp_rw [LSeries.term_of_ne_zero hn]
    have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    exact continuous_const.div (continuous_eulerPoint.const_cpow (Or.inl h))
      (fun _ => Complex.cpow_ne_zero_iff.2 (Or.inl h))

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

/-- The term at index one expresses the smoothing kernel as a difference
of two integrable scalar Perron kernels. -/
theorem integrable_euler_smoothingKernel {y Y h : ℝ} (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h) :
    Integrable (fun t => smoothingKernel y Y h (eulerPoint t)) := by
  have eq (t : ℝ) : smoothingKernel y Y h (eulerPoint t) =
      (1/(h : ℂ))*((Y : ℂ)*inverseKernel Y t - (y : ℂ)*inverseKernel y t) := by
    simpa only [LSeries.term_of_ne_zero (show (1 : ℕ) ≠ 0 by decide), Nat.cast_one,
      Complex.one_cpow, _root_.div_one, _root_.mul_one] using
      smoothing_mul_term (fun _ => 1) hy hY hh (show 0 < (1 : ℕ) by decide) t
  simp_rw [eq]
  exact (((integrable_inverseKernel hY).const_mul (Y : ℂ)).sub
    ((integrable_inverseKernel hy).const_mul (y : ℂ))).const_mul (1/(h : ℂ))

private theorem cutoff_weight (b a : ℝ) (hb : 0 < b) :
    b * max 0 (1-1/(b/a)) = max 0 (b-a) := by
  rw [one_div_div, mul_max_of_nonneg _ _ hb.le, mul_zero, _root_.mul_sub,
    _root_.mul_one, mul_div_cancel₀ _ hb.ne']

/-- The integrated contribution of a single coefficient. -/
theorem integral_smoothing_mul_term (f : ℕ → ℂ) (hf₀ : f 0 = 0) {y Y h : ℝ} (hy : 0 < y) (hY : 0 < Y)
    (hh : 0 < h) (n : ℕ) :
    (∫ t : ℝ, smoothingKernel y Y h (eulerPoint t)*LSeries.term f (eulerPoint t) n) =
      ((2*Real.pi : ℝ) : ℂ)*(f n*((max 0 (Y-n)-max 0 (y-n) : ℝ) : ℂ))/(h : ℂ) := by
  by_cases hn : n = 0
  · subst n; simp [hf₀]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hA : 0 < Y/(n : ℝ) := div_pos hY hn'; have hB : 0 < y/(n : ℝ) := div_pos hy hn'
  simp_rw [smoothing_mul_term f hy hY hh (Nat.pos_of_ne_zero hn)]
  rw [integral_const_mul,integral_sub ((integrable_inverseKernel hA).const_mul (Y : ℂ))
      ((integrable_inverseKernel hB).const_mul (y : ℂ)),
    integral_const_mul,integral_const_mul,inverseKernel_integral _ hA,inverseKernel_integral _ hB,Complex.ofReal_sub,
    ← cutoff_weight Y n hY,← cutoff_weight y n hy]
  push_cast; ring

/-- The exact ramp-weighted prime-power sum before dividing by the
smoothing interval length. Terms beyond the upper cutoff vanish. -/
noncomputable def smoothedPrimeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (y Y : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (Y+1),
    χ n * ((Λ n : ℝ) : ℂ) * (((Y : ℝ)-n-max 0 ((y : ℝ)-n) : ℝ) : ℂ)

/-- Exact ramp-weighted prime-power sum from the normalized Euler-line integral. -/
theorem euler_smoothed_primeSum_exact {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (y Y : ℕ) (hy : 0 < y) (hyY : y ≤ Y) {h : ℝ} (hh : 0 < h) :
    (∫ t : ℝ, smoothingKernel y Y h (eulerPoint t) *
      (-deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t)))/
      ((2*Real.pi : ℝ) : ℂ) = smoothedPrimeSum χ y Y/(h : ℂ) := by
  let f : ℕ → ℂ := ↗χ * ↗Λ; let ramp := fun n : ℕ => ((max 0 ((Y : ℝ)-n)-max 0 ((y : ℝ)-n) : ℝ) : ℂ)
  have hy' : 0 < (y : ℝ) := Nat.cast_pos.2 hy; have hY' : 0 < (Y : ℝ) := Nat.cast_pos.2 (hy.trans_le hyY)
  have hyY' : (y : ℝ) ≤ Y := by exact_mod_cast hyY
  simp_rw [show ∀ t : ℝ, -deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t) = LSeries f (eulerPoint t) from
    fun t => by have hr : 1 < (eulerPoint t).re := by simp
                rw [χ.deriv_LFunction_eq_deriv_LSeries hr,χ.LFunction_eq_LSeries hr,← χ.LSeries_twist_vonMangoldt_eq hr] ]
  rw [euler_line_interchange f (χ.LSeriesSummable_twist_vonMangoldt (by norm_num)) (integrable_euler_smoothingKernel hy' hY' hh)]
  simp_rw [integral_smoothing_mul_term f (by change χ ((0 : ℕ) : ZMod q)*((Λ 0 : ℝ) : ℂ) = 0; simp) hy' hY' hh]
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
    measure_congr (Ioi_ae_eq_Ici.symm.inter .rfl),Set.inter_comm,Set.Ioc_inter_Ioi,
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

/-- Exact smoothing identity for the report's prime-power average. -/
theorem euler_smoothed_stepAverage_exact {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (y Y : ℕ) (hy : 0 < y) (hyY : y ≤ Y) {h : ℝ} (hh : 0 < h) :
    (∫ t : ℝ, smoothingKernel y Y h (eulerPoint t) *
      (-deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t)))/
      ((2*Real.pi : ℝ) : ℂ) =
        (∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep χ Y v)/(h : ℂ) := by
  rw [euler_smoothed_primeSum_exact χ y Y hy hyY hh,integral_finitePrimePowerStep χ y Y hyY]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrimeAverage
