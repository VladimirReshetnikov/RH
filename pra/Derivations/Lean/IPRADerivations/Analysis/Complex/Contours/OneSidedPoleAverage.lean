import IPRADerivations.Analysis.Complex.CoordinateLines
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The truncated pole average used by the one-sided left contour

The density bound for the pole is integrated over arbitrary finite-area
sets. The truncation is the one used before the rational side
selection, so the cap does not depend on the chosen safety radius.
-/

set_option autoImplicit false

open LeanProofs.IPRA.Analysis.Complex.CoordinateLines (horizontal_sub_norm vertical_sub_norm)

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPoleAverage

open MeasureTheory Set
open scoped ENNReal Interval BigOperators

/-- The bounded majorant for an individual logarithmic derivative pole. -/
noncomputable def truncatedPole (a : ℂ) (η : ℝ) (z : ℂ) : ℝ :=
  (max ‖z-a‖ η)⁻¹

theorem truncatedPole_nonneg (a : ℂ) (η : ℝ) (z : ℂ) :
    0 ≤ truncatedPole a η z :=
  inv_nonneg.mpr ((norm_nonneg _).trans (le_max_left _ _))

theorem truncatedPole_le (a : ℂ) {η : ℝ} (hη : 0 < η) (z : ℂ) :
    truncatedPole a η z ≤ η⁻¹ :=
  inv_anti₀ hη (le_max_right _ _)

/-- The truncated pole is `1 / η^2`-Lipschitz in `ℂ`. -/
theorem truncatedPole_dist_le (a : ℂ) {η : ℝ} (hη : 0 < η) (z w : ℂ) :
    |truncatedPole a η z - truncatedPole a η w| ≤ ‖z - w‖ / η^2 := by
  let A := max ‖z - a‖ η; let B := max ‖w - a‖ η
  have hA : 0 < A := hη.trans_le (le_max_right _ _)
  have hB : 0 < B := hη.trans_le (le_max_right _ _)
  have gap : |A - B| ≤ ‖z - w‖ := (abs_max_sub_max_le_abs _ _ _).trans
    (by simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z - a) (w - a))
  change |A⁻¹ - B⁻¹| ≤ _
  rw [show A⁻¹ - B⁻¹ = (B - A) / (A * B) by field_simp, abs_div, abs_of_pos (mul_pos hA hB), abs_sub_comm B A]
  exact (div_le_div_of_nonneg_right gap (mul_nonneg hA.le hB.le)).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hη _)
      (by rw [pow_two]; exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hη.le hA.le))

private theorem truncatedPole_continuous (a : ℂ) {η : ℝ} (hη : 0 < η) :
    Continuous (truncatedPole a η) :=
  ((continuous_id.sub continuous_const).norm.max continuous_const).inv₀
    (fun z => (hη.trans_le (le_max_right ‖z-a‖ η)).ne')

theorem truncatedPole_integrableOn (E : Set ℂ) (hE : volume E ≠ ∞) (a : ℂ) {η : ℝ}
    (hη : 0 < η) : IntegrableOn (truncatedPole a η) E :=
  (integrableOn_const (C := η⁻¹) hE).mono' (truncatedPole_continuous a hη).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncatedPole_nonneg a η z)]; exact truncatedPole_le a hη z)

private theorem tail_subset_ball (a : ℂ) {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    {z | t < truncatedPole a η z} ⊆ Metric.ball a t⁻¹ := fun z hz => by
  rw [Metric.mem_ball, dist_eq_norm]
  exact (le_max_left _ _).trans_lt ((lt_inv_comm₀ ht (hη.trans_le (le_max_right _ _))).1 hz)

private theorem ball_measure_bound (a : ℂ) {t : ℝ} (ht : 0 < t) :
    (volume : Measure ℂ).real (Metric.ball a t⁻¹) ≤ 4*(t^2)⁻¹ := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi, inv_pow]
  exact (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by positivity)).trans_eq (mul_comm _ _)

private theorem inv_sq_integrableOn {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Ioi u) :=
  (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hu).congr_fun
    (fun t ht => by change t ^ (-(2 : ℝ)) = (t^2)⁻¹; rw [Real.rpow_neg (hu.trans (mem_Ioi.1 ht)).le]; norm_num)
    measurableSet_Ioi

private theorem inv_sq_integral {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi u, (t^2)⁻¹ = u⁻¹ := by
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ => t ^ (-2 : ℝ)) fun t ht => by
    dsimp only; rw [Real.rpow_neg (hu.trans (mem_Ioi.1 ht)).le]; norm_num,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hu]
  norm_num [Real.rpow_neg_one]

/-- The finite-area pole bound, uniformly in the truncation and root.
The two portions of the layer-cake integral cost (2\sqrt{|E|}) each. -/
theorem integral_truncatedPole_le (E : Set ℂ) (hE : volume E ≠ ∞) (a : ℂ) {η : ℝ} (hη : 0 < η) :
    ∫ z in E, truncatedPole a η z ≤ 4*Real.sqrt ((volume : Measure ℂ).real E) := by
  let A := (volume : Measure ℂ).real E; let μ := (volume : Measure ℂ).restrict E
  let f := truncatedPole a η; let g := fun t : ℝ => μ.real {z | t < f z}
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hA with hz | hp
  · simp [Measure.restrict_eq_zero.2 (((ENNReal.toReal_eq_zero_iff _).1 hz.symm).resolve_right hE)]
  let ρ := Real.sqrt A; let u := 2/ρ
  have hρ : 0 < ρ := Real.sqrt_pos.2 hp; have hu : 0 < u := by dsimp [u]; positivity
  have hgc : Measurable g :=
    (show Antitone fun t : ℝ => μ {z | t < f z} from
      fun _ _ hst => measure_mono fun _ ht => hst.trans_lt ht).measurable.ennreal_toReal
  have hga (t : ℝ) : g t ≤ A := by
    simpa [g, μ, A, measureReal_restrict_apply_univ] using
      measureReal_mono (μ := μ) (subset_univ {z | t < f z}) (by simpa [μ] using hE)
  have hgb (t : ℝ) (ht : 0 < t) : g t ≤ 4*(t^2)⁻¹ :=
    (ENNReal.toReal_mono (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)
      ((Measure.restrict_apply_le (μ := volume) E _).trans (measure_mono (tail_subset_ball a hη ht)))).trans
      (ball_measure_bound a ht)
  let B₁ := (Ioc 0 u).indicator (fun _ => A); let B₂ := (Ioi u).indicator (fun t : ℝ => 4*(t^2)⁻¹)
  have hb₁ : Integrable B₁ volume := (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (C := A) (by simp))
  have hb₂ : Integrable B₂ volume := (integrable_indicator_iff measurableSet_Ioi).2 ((inv_sq_integrableOn hu).const_mul 4)
  have hn : 0 ≤ᵐ[volume] (B₁+B₂) := Filter.Eventually.of_forall fun t =>
    add_nonneg (indicator_nonneg (fun _ _ => hA) t) (indicator_nonneg (fun _ _ => by positivity) t)
  have hd : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), ‖g t‖ ≤ (B₁+B₂) t := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g t from ENNReal.toReal_nonneg)]
    change g t ≤ B₁ t+B₂ t
    by_cases htu : t ≤ u
    · simpa [B₁, B₂, indicator_of_mem (show t ∈ Ioc 0 u from ⟨ht, htu⟩),
        indicator_of_notMem (show t ∉ Ioi u from not_lt.mpr htu)] using hga t
    · simpa [B₁, B₂, indicator_of_notMem (show t ∉ Ioc 0 u from fun hg => htu hg.2),
        indicator_of_mem (show t ∈ Ioi u from lt_of_not_ge htu)] using hgb t ht
  have hB : Integrable (B₁+B₂) volume := hb₁.add hb₂
  calc
    ∫ z in E, truncatedPole a η z = ∫ t in Ioi 0, g t :=
      (truncatedPole_integrableOn E hE a hη).integral_eq_integral_meas_lt (Filter.Eventually.of_forall (truncatedPole_nonneg a η))
    _ ≤ ∫ t in Ioi 0, (B₁+B₂) t := integral_mono_ae (hB.integrableOn.mono' hgc.aestronglyMeasurable hd) hB.integrableOn
      (by filter_upwards [hd] with t ht; exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ht))
    _ ≤ ∫ t : ℝ, (B₁+B₂) t := setIntegral_le_integral hB hn
    _ = A*u+4*u⁻¹ := by
      change (∫ t : ℝ, B₁ t+B₂ t) = _
      rw [integral_add hb₁ hb₂, integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul, sub_zero, mul_comm,
        integral_indicator measurableSet_Ioi, integral_const_mul, inv_sq_integral hu]
    _ = _ := by rw [← Real.sq_sqrt hA]; dsimp [ρ, u]; field_simp; ring

/-- The unit-height strip used to average the left abscissa. Either sign
uses this strip, with bottom ordinate (j) or (-j-1). -/
noncomputable def leftStrip (u : ℝ) : Set ℂ :=
  Complex.reProdIm (Icc (1/4) (3/8)) (Icc u (u+1))

private theorem left_strip_volume (u : ℝ) :
    (volume : Measure ℂ) (leftStrip u) = ENNReal.ofReal (1/8) := by
  change (volume : Measure ℂ) (Complex.measurableEquivRealProd ⁻¹' (Icc (1/4 : ℝ) (3/8) ×ˢ Icc u (u+1))) = _
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Icc, add_sub_cancel_left]; norm_num

private theorem pole_leftStrip_le (u : ℝ) (a : ℂ) {η : ℝ} (hη : 0 < η) :
    ∫ z in leftStrip u, truncatedPole a η z ≤ (12 : ℝ)/8 := by
  refine (integral_truncatedPole_le (leftStrip u) (by rw [left_strip_volume]; simp) a hη).trans ?_
  rw [measureReal_def, left_strip_volume, ENNReal.toReal_ofReal (by norm_num)]
  linarith [Real.sqrt_le_iff.2 (show 0 ≤ (3/8 : ℝ) ∧ (1/8 : ℝ) ≤ (3/8)^2 by norm_num)]

/-- The regularized majorant on a left bin. Roots may repeat in the indexed list.
The constant two pays for the extra principal pole when it is present. -/
noncomputable def leftMajorant {ι : Type*} (s : Finset ι) (α : ι → ℂ) (d η : ℝ) (z : ℂ) : ℝ :=
  (850*d+2) + ∑ i ∈ s, truncatedPole (α i) η z

/-- Summing the pole estimates gives a uniform bound on the change of
the majorant, independently of its constant term. -/
theorem leftMajorant_dist_le {ι : Type*} (s : Finset ι) (α : ι → ℂ) (d : ℝ)
    {η : ℝ} (hη : 0 < η) (z w : ℂ) :
    |leftMajorant s α d η z-leftMajorant s α d η w| ≤ ((s.card : ℝ)/η^2)*‖z-w‖ := by
  simp only [leftMajorant, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => truncatedPole_dist_le (α i) hη z w).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_mul_eq_mul_div]

theorem leftMajorant_horizontal_change {ι : Type*} (s : Finset ι) (α : ι → ℂ) (d : ℝ)
    {η : ℝ} (hη : 0 < η) (t x y : ℝ) :
    |leftMajorant s α d η ⟨x,t⟩-leftMajorant s α d η ⟨y,t⟩| ≤ ((s.card : ℝ)/η^2)*|x-y| := by
  simpa only [horizontal_sub_norm] using
    leftMajorant_dist_le s α d hη ⟨x,t⟩ ⟨y,t⟩

theorem leftMajorant_vertical_change {ι : Type*} (s : Finset ι) (α : ι → ℂ) (d : ℝ)
    {η : ℝ} (hη : 0 < η) (x t u : ℝ) :
    |leftMajorant s α d η ⟨x,t⟩-leftMajorant s α d η ⟨x,u⟩| ≤ ((s.card : ℝ)/η^2)*|t-u| := by
  simpa only [vertical_sub_norm] using
    leftMajorant_dist_le s α d hη ⟨x,t⟩ ⟨x,u⟩

/-- The exact left abscissa mean of the regularized local majorant is at most (1400d).
The local disk argument supplies the (850d) remainder and the root count (45d). -/
theorem left_majorant_area_mean {ι : Type*} (s : Finset ι) (α : ι → ℂ) (u : ℝ) {d η : ℝ}
    (hd : 1 ≤ d) (hη : 0 < η) (hroots : (s.card : ℝ) ≤ 45*d) :
    (∫ z in leftStrip u, leftMajorant s α d η z) ≤ (1400*d)/8 := by
  let E := leftStrip u
  have hfin : (volume : Measure ℂ) E ≠ ∞ := by rw [left_strip_volume]; simp
  have hs (i : ι) : IntegrableOn (truncatedPole (α i) η) E := truncatedPole_integrableOn E hfin (α i) hη
  change (∫ z in E, (850*d+2)+∑ i ∈ s, truncatedPole (α i) η z) ≤ _
  rw [integral_add (integrableOn_const (C := 850*d+2) hfin) (integrable_finsetSum s fun i _ => hs i),
    integral_finsetSum s (fun i _ => hs i), setIntegral_const,
    show (volume : Measure ℂ).real E = 1/8 by rw [measureReal_def, left_strip_volume, ENNReal.toReal_ofReal (by norm_num)],
    smul_eq_mul]
  have htotal : (∑ i ∈ s, ∫ z in E, truncatedPole (α i) η z) ≤ (s.card : ℝ)*(12/8) :=
    (Finset.sum_le_sum fun i _ => pole_leftStrip_le u (α i) hη).trans_eq (by simp [nsmul_eq_mul])
  linarith

theorem continuous_leftMajorant {ι : Type*} (s : Finset ι) (α : ι → ℂ) (d : ℝ)
    {η : ℝ} (hη : 0 < η) : Continuous (leftMajorant s α d η) :=
  continuous_const.add (continuous_finsetSum s fun i _ => truncatedPole_continuous (α i) hη)

/-- Use the literal iterated integrals over abscissas and ordinates from the left-side
averaging step. The factor eight divides by the width of the abscissa interval. -/
theorem left_majorant_mean {ι : Type*} (s : Finset ι) (α : ι → ℂ) (u : ℝ) {d η : ℝ}
    (hd : 1 ≤ d) (hη : 0 < η) (hroots : (s.card : ℝ) ≤ 45*d) :
    8*(∫ c : ℝ in (1/4)..(3/8), ∫ t : ℝ in u..(u+1), leftMajorant s α d η ⟨c,t⟩) ≤ 1400*d := by
  let F := leftMajorant s α d η; let A := Icc (1/4 : ℝ) (3/8); let B := Icc u (u+1)
  let f : ℝ × ℝ → ℝ := fun p => F (Complex.measurableEquivRealProd.symm p)
  have hfi : IntegrableOn f (A ×ˢ B) (volume : Measure (ℝ × ℝ)) :=
    ((continuous_leftMajorant s α d hη).comp Complex.equivRealProdCLM.symm.continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hswap : (∫ z in leftStrip u, F z) = ∫ c in A, ∫ t in B, F ⟨c,t⟩ := by
    rw [show (∫ z in leftStrip u, F z) = ∫ p in A ×ˢ B, f p by
      change (∫ z in Complex.measurableEquivRealProd ⁻¹' (A ×ˢ B), F z) = _
      simpa only [Function.comp_apply, f, MeasurableEquiv.symm_apply_apply] using
        Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding f (A ×ˢ B), Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod] at hfi
    exact setIntegral_prod f hfi
  rw [intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [intervalIntegral.integral_of_le (show u ≤ u+1 by linarith), ← integral_Icc_eq_integral_Ioc]
  rw [← hswap]
  linarith [left_majorant_area_mean s α u hd hη hroots]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPoleAverage
