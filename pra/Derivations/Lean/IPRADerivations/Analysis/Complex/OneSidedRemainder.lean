import IPRADerivations.Analysis.Complex.OneSidedSplitPolynomial
import IPRADerivations.Analysis.Complex.PositiveRealDerivative
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The logarithmic derivative of the reflected zero-free remainder

After centering, every affine factor is a constant times (1+bz).
On the chosen open disk these normalized factors each have positive
real part. The sum of their principal logarithms therefore gives a
single logarithmic derivative for the whole reflected product.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRemainder

open Metric Set
open scoped BigOperators ComplexConjugate Topology
open OneSidedSplitPolynomial

private noncomputable def coefficient {ι : Type*} [DecidableEq ι] (picked : Finset ι)
    (α : ι → ℂ) (c : ℂ) (R : ℝ) (i : ι) : ℂ :=
  if i ∈ picked then -conj (α i-c)/(R : ℂ)^2 else (c-α i)⁻¹

private theorem coefficient_norm {ι : Type*} [DecidableEq ι] (s picked : Finset ι) (α : ι → ℂ)
    (c : ℂ) {R : ℝ} (hR : 0 < R) (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R)
    (houtside : ∀ i ∈ s, i ∉ picked → R ≤ ‖c-α i‖) {i : ι} (hi : i ∈ s) :
    ‖coefficient picked α c R i‖ ≤ R⁻¹ := by
  by_cases hm : i ∈ picked
  · rw [coefficient, ite_eq_left hm, norm_div, norm_neg, Complex.norm_conj, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_sub_rev, div_le_iff₀ (pow_pos hR _)]
    exact (hinside i hm).trans_eq (by field_simp)
  · rw [coefficient, ite_eq_right hm, norm_inv]
    exact inv_anti₀ hR (houtside i hi hm)

private theorem normalize_reflected {ι : Type*} [DecidableEq ι] (s picked : Finset ι) (α : ι → ℂ)
    (leading c : ℂ) {R : ℝ} (hR : 0 < R) (hsub : picked ⊆ s)
    (houtside : ∀ i ∈ s, i ∉ picked → R ≤ ‖c-α i‖) (w : ℂ) :
    reflectedProduct s picked α leading c R w =
      reflectedProduct s picked α leading c R c *
        ∏ i ∈ s, (1 + coefficient picked α c R i*(w-c)) := by
  have hRN : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  let a := coefficient picked α c R
  let f := fun i => 1+a i*(w-c)
  have hOutProduct : (∏ i ∈ s \ picked, (w-α i)) =
      (∏ i ∈ s \ picked, (c-α i)) * ∏ i ∈ s \ picked, f i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.1 hi
    have nz : c-α i ≠ 0 := norm_pos_iff.1 (hR.trans_le (houtside i hs hn))
    dsimp [f, a, coefficient]; rw [ite_eq_right hn]; field_simp; ring
  have hInProduct : (∏ i ∈ picked, reflected c R (α i) w) =
      (∏ i ∈ picked, (R : ℂ)) * ∏ i ∈ picked, f i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    dsimp [f, a, coefficient, reflected]; rw [ite_eq_left hi]; field_simp; ring
  rw [reflectedProduct, reflectedProduct, hInProduct, hOutProduct]
  change _ = leading * (∏ i ∈ s \ picked, (c-α i)) *
    (∏ i ∈ picked, reflected c R (α i) c) * ∏ i ∈ s, f i
  simp_rw [show ∀ i, reflected c R (α i) c = (R : ℂ) by intro; simp [reflected, pow_two, hRN]]
  rw [← Finset.prod_sdiff hsub]; ring

private theorem affine_re_pos {a w : ℂ} {R : ℝ} (hR : 0 < R) (ha : ‖a‖ ≤ R⁻¹) (hw : ‖w‖ < R) :
    0 < (1+a*w).re := by
  have hn : ‖a*w‖ < 1 := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hw (inv_pos.2 hR))).trans_eq (inv_mul_cancel₀ hR.ne')
  have h := (neg_le_abs (a*w).re).trans_lt ((Complex.abs_re_le_norm (a*w)).trans_lt hn)
  simp only [Complex.add_re, Complex.one_re]; linarith

private theorem aff_log_derivative (a w : ℂ) (h : 0 < (1+a*w).re) :
    HasDerivAt (fun v => Complex.log (1+a*v)) (a/(1+a*w)) w := by
  simpa only [Function.comp_def, id_eq, mul_one, div_eq_mul_inv, mul_comm] using
    (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.2 (Or.inl h))).comp w
      (((hasDerivAt_id w).const_mul a).const_add 1)

/-- The sharp expression for the actual reflected product on the original disk.
The chosen factors are those inside the radius. Every other root is on
or outside the boundary of that disk. -/
theorem remainder_log_derivative_bound {ι : Type*} [DecidableEq ι]
    (s picked : Finset ι) (α : ι → ℂ) (leading c : ℂ) {R M L₀ : ℝ}
    (hR : 0 < R) (hL : 0 < L₀) (hsub : picked ⊆ s)
    (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R)
    (houtside : ∀ i ∈ s, i ∉ picked → R ≤ ‖c-α i‖)
    (hbound : ∀ z ∈ sphere c R, ‖(splitPolynomial s α leading).eval z‖ ≤ M)
    (hcenter : L₀ ≤ ‖(splitPolynomial s α leading).eval c‖)
    {z : ℂ} (hz : ‖z-c‖ < R) :
    ‖logDeriv (reflectedProduct s picked α leading c R) z‖ ≤
      2*R*Real.log (M/L₀)/(R-‖z-c‖)^2 := by
  let a := coefficient picked α c R
  let V := reflectedProduct s picked α leading c R
  let G := fun w : ℂ => (Real.log (M/‖V c‖) : ℂ) - ∑ i ∈ s, Complex.log (1+a i*w)
  have hc := hcenter.trans (reflected_center_ge s picked α leading c hR hsub hinside)
  have hcpos : 0 < ‖V c‖ := hL.trans_le hc
  have hM : 0 < M := hcpos.trans_le (reflected_bound s picked α leading c hR hsub hbound (mem_closedBall_self hR.le))
  have hfPos (i : ι) (hi : i ∈ s) (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) : 0 < (1+a i*w).re :=
    affine_re_pos hR (coefficient_norm s picked α c hR hinside houtside hi) (mem_ball_zero_iff.1 hw)
  have hfNZ (i : ι) (hi : i ∈ s) (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) : 1+a i*w ≠ 0 :=
    ne_of_apply_ne Complex.re (hfPos i hi w hw).ne'
  have hRe (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) : 0 ≤ (G w).re := by
    have hn : ‖V (c+w)‖ = ‖V c‖ * ∏ i ∈ s, ‖1+a i*w‖ := by
      simpa only [V, a, norm_mul, Complex.norm_prod, add_sub_cancel_left] using
        congrArg norm (normalize_reflected s picked α leading c hR hsub houtside (c+w))
    have hnz (i : ι) (hi : i ∈ s) : ‖1+a i*w‖ ≠ 0 := norm_ne_zero_iff.2 (hfNZ i hi w hw)
    have hlog := Real.log_le_log
      (hn ▸ mul_pos hcpos (Finset.prod_pos fun i hi => norm_pos_iff.2 (hfNZ i hi w hw)))
      (reflected_bound s picked α leading c hR hsub hbound (by
        simpa [mem_closedBall, dist_eq_norm] using (mem_ball_zero_iff.1 hw).le))
    rw [hn, Real.log_mul hcpos.ne' (Finset.prod_ne_zero_iff.2 hnz), Real.log_prod hnz] at hlog
    simp only [G, Complex.sub_re, Complex.ofReal_re, Complex.re_sum, Complex.log_re,
      Real.log_div hM.ne' hcpos.ne']
    linarith
  have hdG (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) : HasDerivAt G (-(∑ i ∈ s, a i/(1+a i*w))) w := by
    simpa only [G, zero_sub] using (hasDerivAt_const w (Real.log (M/‖V c‖) : ℂ)).fun_sub
      (HasDerivAt.fun_sum fun i hi => aff_log_derivative (a i) w (hfPos i hi w hw))
  have hw : z-c ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 hz
  have hdBound := PositiveRealDerivative.derivative_of_nonneg_re G hR
    (fun w hw => (hdG w hw).differentiableAt.differentiableWithinAt) hRe hw
  have hG0le : (G 0).re ≤ Real.log (M/L₀) := by
    simpa [G] using Real.log_le_log (div_pos hM hcpos) (div_le_div_of_nonneg_left hM.le hL hc)
  have hprod : V = fun y => V c * ∏ i ∈ s, (1+a i*(y-c)) :=
    funext (normalize_reflected s picked α leading c hR hsub houtside)
  have hld : logDeriv V z = ∑ i ∈ s, a i/(1+a i*(z-c)) := by
    rw [hprod, logDeriv_const_mul _ _ (norm_pos_iff.1 hcpos),
      logDeriv_pointwise_prod (f := fun i y => 1+a i*(y-c))
        (fun i hi => hfNZ i hi (z-c) hw) (fun _ _ => by fun_prop)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht := (((hasDerivAt_id z).sub_const c).const_mul (a i)).const_add 1
    simp only [mul_one, id_eq] at ht; rw [logDeriv_apply, ht.deriv]
  rw [(hdG (z-c) hw).deriv, norm_neg, ← hld] at hdBound
  exact hdBound.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hG0le (by positivity)) (sq_nonneg _))

private theorem reflected_denom_norm {c a z : ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ‖c-a‖ ≤ R) :
    R*(R-‖z-c‖) ≤ ‖(R : ℂ)^2-conj (a-c)*(z-c)‖ := by
  have h := norm_sub_norm_le ((R : ℂ)^2) (conj (a-c)*(z-c))
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul,
    Complex.norm_conj, norm_sub_rev a c] at h
  nlinarith only [h, mul_le_mul_of_nonneg_right ha (norm_nonneg (z - c))]

private theorem reflected_ne_zero {c a z : ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ‖c-a‖ ≤ R) (hz : ‖z-c‖ < R) : reflected c R a z ≠ 0 :=
  div_ne_zero (norm_pos_iff.1 ((mul_pos hR (sub_pos.2 hz)).trans_le
    (reflected_denom_norm hR ha))) (by exact_mod_cast hR.ne')

private theorem reflected_hasDerivAt (c a z : ℂ) (R : ℝ) :
    HasDerivAt (reflected c R a) ((-conj (a-c))/(R : ℂ)) z := by
  unfold reflected
  simpa only [id_eq, mul_one, zero_sub] using
    ((hasDerivAt_const z ((R : ℂ)^2)).fun_sub
      (((hasDerivAt_id z).sub_const c).const_mul (conj (a-c)))).div_const (R : ℂ)

/-- The derivative contribution from one reflected affine factor. -/
theorem reflected_correction_bound {c a z : ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ‖c-a‖ ≤ R) (hz : ‖z-c‖ < R) :
    ‖logDeriv (reflected c R a) z‖ ≤ (R-‖z-c‖)⁻¹ := by
  have hdist : 0 < R - ‖z - c‖ := sub_pos.2 hz
  have hden := reflected_denom_norm (z := z) hR ha
  have hB : 0 < ‖(R : ℂ) ^ 2 - conj (a - c) * (z - c)‖ := (mul_pos hR hdist).trans_le hden
  rw [logDeriv_apply, (reflected_hasDerivAt c a z R).deriv, reflected]
  simp only [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR, norm_sub_rev a c, div_div_div_cancel_right₀ hR.ne']
  exact ((div_le_div_of_nonneg_right ha hB.le).trans
    (div_le_div_of_nonneg_left hR.le (mul_pos hR hdist) hden)).trans_eq (by field_simp)

private theorem split_logDeriv_partition {ι : Type*} [DecidableEq ι]
    (s picked : Finset ι) (α : ι → ℂ) (leading c : ℂ) {R : ℝ} (hR : 0 < R)
    (hsub : picked ⊆ s) (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R)
    (hlead : leading ≠ 0) {z : ℂ} (hz : ‖z-c‖ < R) (hno : ∀ i ∈ s, z ≠ α i) :
    logDeriv (fun y => (splitPolynomial s α leading).eval y) z =
      logDeriv (reflectedProduct s picked α leading c R) z +
        ∑ i ∈ picked, ((z-α i)⁻¹-logDeriv (reflected c R (α i)) z) := by
  let A := fun y : ℂ => (splitPolynomial (s \ picked) α leading).eval y
  let B := fun y : ℂ => ∏ i ∈ picked, reflected c R (α i) y
  have eq : reflectedProduct s picked α leading c R = fun y => A y * B y := by
    funext y; simp [A, B, reflectedProduct, eval_splitPolynomial]
  have hAno : A z ≠ 0 := by
    simp only [A, eval_splitPolynomial]
    exact mul_ne_zero hlead (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.mpr (hno i (Finset.mem_sdiff.1 hi).1))
  have hBno : B z ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => reflected_ne_zero hR (hinside i hi) hz
  have hAd : DifferentiableAt ℂ A z := by simp_rw [A, eval_splitPolynomial]; fun_prop
  have hBd : DifferentiableAt ℂ B z := .fun_finsetProd fun i _ =>
    (reflected_hasDerivAt c (α i) z R).differentiableAt
  rw [split_logDeriv s α leading z hlead hno, eq, logDeriv_pointwise_mul z hAno hBno hAd hBd,
    split_logDeriv (s \ picked) α leading z hlead fun i hi => hno i (Finset.mem_sdiff.1 hi).1,
    logDeriv_pointwise_prod (fun i hi => reflected_ne_zero hR (hinside i hi) hz)
      (fun i _ => (reflected_hasDerivAt c (α i) z R).differentiableAt),
    Finset.sum_sub_distrib, ← Finset.sum_sdiff hsub]
  abel

theorem disk_log_ge_one (q j : ℕ) (hq : 0 < q) :
    1 ≤ Real.log (1600*(q : ℝ)*(j+8)^2) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hj : (8 : ℝ) ≤ (j : ℝ)+8 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsq : (64 : ℝ) ≤ ((j : ℝ)+8)^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hq1 (sq_nonneg ((j : ℝ)+8))
  have hbig : (3 : ℝ) ≤ 1600*(q : ℝ)*(j+8)^2 := by linarith
  apply (Real.le_log_iff_exp_le (by positivity)).2
  exact Real.exp_one_lt_three.le.trans hbig

/-- The exact (400d) estimate in the unit-bin range of the source. -/
theorem remainder_400 {ι : Type*} [DecidableEq ι]
    (s picked : Finset ι) (α : ι → ℂ) (leading c : ℂ) (q j : ℕ) (hq : 0 < q)
    {R : ℝ} (hRlo : 123/64 < R) (hRhi : R < 77/40) (hsub : picked ⊆ s)
    (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R)
    (houtside : ∀ i ∈ s, i ∉ picked → R ≤ ‖c-α i‖)
    (hbound : ∀ z ∈ sphere c (63/32), ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(j+8)^2)
    (hcenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval c‖)
    {z : ℂ} (hz : ‖z-c‖ ≤ 233/128) :
    ‖logDeriv (reflectedProduct s picked α leading c R) z‖ ≤
      400*Real.log (1600*(q : ℝ)*(j+8)^2) := by
  have hR : 0 < R := by linarith
  let d := Real.log (1600 * (q : ℝ) * (j + 8) ^ 2)
  have hd : 0 ≤ d := zero_le_one.trans (disk_log_ge_one q j hq)
  have hlocal w (hw : w ∈ sphere c R) :
      ‖(splitPolynomial s α leading).eval w‖ ≤ 200 * (q : ℝ) * (j + 8) ^ 2 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((by simp_rw [eval_splitPolynomial]; fun_prop :
        Differentiable ℂ (fun y => (splitPolynomial s α leading).eval y)).diffContOnCl)
      (fun y hy => hbound y (frontier_ball_subset_sphere hy))
      (subset_closure (by rw [mem_ball, mem_sphere.1 hw]; linarith))
  have hb := remainder_log_derivative_bound s picked α leading c hR (by norm_num : (0 : ℝ) < 1/8)
    hsub hinside houtside hlocal hcenter (by linarith)
  rw [show (200 * (q : ℝ) * ((j : ℝ) + 8) ^ 2) / (1 / 8) = 1600 * (q : ℝ) * (j + 8) ^ 2 by ring] at hb
  refine hb.trans ((div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < R - ‖z - c‖))).2 ?_)
  have hsq : (1 / 100 : ℝ) ≤ (R - ‖z - c‖) ^ 2 := by nlinarith
  change 2 * R * d ≤ (400 * d) * (R - ‖z - c‖) ^ 2
  nlinarith

/-- The source's (850d) local bound for the actual split approximant,
with the simple poles of the chosen root indices displayed individually. -/
theorem split_logDeriv_850 {ι : Type*} [DecidableEq ι]
    (s picked : Finset ι) (α : ι → ℂ) (leading c : ℂ) (q j : ℕ) (hq : 0 < q)
    {R : ℝ} (hRlo : 123/64 < R) (hRhi : R < 77/40) (hsub : picked ⊆ s)
    (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R)
    (houtside : ∀ i ∈ s, i ∉ picked → R ≤ ‖c-α i‖)
    (hbound : ∀ z ∈ sphere c (63/32), ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(j+8)^2)
    (hcenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval c‖)
    {z : ℂ} (hz : ‖z-c‖ ≤ 233/128) (hno : ∀ i ∈ s, z ≠ α i) :
    ‖logDeriv (fun y => (splitPolynomial s α leading).eval y) z‖ ≤
      850*Real.log (1600*(q : ℝ)*(j+8)^2) + ∑ i ∈ picked, ‖z-α i‖⁻¹ := by
  let d := Real.log (1600 * (q : ℝ) * (j + 8) ^ 2)
  have hR : 0 < R := by linarith
  have hlead : leading ≠ 0 := fun hd => by simp [eval_splitPolynomial, hd] at hcenter; linarith
  have hcount : (picked.card : ℝ) ≤ 45 * d :=
    (contour_root_caps s picked ∅ α leading c q j hsub (Finset.empty_subset _)
      (fun i hi => (hinside i hi).trans hRhi.le) (by simp) hbound hcenter).1
  have hV := remainder_400 s picked α leading c q j hq hRlo hRhi hsub hinside houtside hbound hcenter hz
  rw [split_logDeriv_partition s picked α leading c hR hsub hinside hlead (by linarith) hno]
  have hc : (R - ‖z - c‖)⁻¹ ≤ 10 :=
    (inv_anti₀ (by positivity : (0 : ℝ) < 1 / 10) (by linarith)).trans_eq (by norm_num)
  have hs : ‖∑ i ∈ picked, ((z - α i)⁻¹ - logDeriv (reflected c R (α i)) z)‖ ≤
      ∑ i ∈ picked, ‖z - α i‖⁻¹ + (picked.card : ℝ) * 10 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => ‖z - α i‖⁻¹ + 10)
      fun i hi => ?_).trans_eq ?_)
    · exact (norm_sub_le _ _).trans (by
        rw [norm_inv]
        exact _root_.add_le_add le_rfl ((reflected_correction_bound hR (hinside i hi) (by linarith)).trans hc))
    · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact (norm_add_le _ _).trans ((add_le_add hV hs).trans (by linarith))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRemainder
