import Mathlib.Analysis.Complex.Schwarz

/-!
# A sharp disk derivative bound for a positive real part

The Cayley map at the center controls the real part at the evaluation
point. A second Cayley map at that point and a disk automorphism give
the Schwarz derivative estimate with the distance-squared denominator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositiveRealDerivative

open Metric Set
open scoped ComplexConjugate Topology

private noncomputable def cayley (a z : ℂ) : ℂ := (z-a)/(z+conj a)

private theorem cayley_denom {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    z+conj a ≠ 0 := by
  intro h; have h₀ := congrArg Complex.re h
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h₀; linarith

private theorem norm_cayley_lt_one {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    ‖cayley a z‖ < 1 := by
  have hd : 0 < ‖z+conj a‖ := norm_pos_iff.mpr (cayley_denom ha hz)
  rw [cayley, norm_div, div_lt_one hd]
  apply (sq_lt_sq₀ (norm_nonneg _) hd.le).1
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, ← sub_eq_add_neg]
  nlinarith [mul_pos ha hz]

private theorem cayley_at {a : ℂ} (ha : 0 < a.re) :
    HasDerivAt (cayley a) (((2*a.re : ℝ) : ℂ)⁻¹) a := by
  have hres : HasDerivAt (cayley a) ((a+conj a)/(a+conj a)^2) a := by
    change HasDerivAt ((fun z : ℂ => z-a) / (fun z : ℂ => z+conj a)) _ a
    simpa only [id_eq, sub_self, one_mul, zero_mul, sub_zero] using
      ((hasDerivAt_id a).sub_const a).div ((hasDerivAt_id a).add_const (conj a)) (cayley_denom ha ha)
  convert hres using 1
  rw [← show a+conj a = ((2*a.re : ℝ) : ℂ) by apply Complex.ext <;> simp [two_mul]]; field_simp

private noncomputable def move (a z : ℂ) : ℂ := (a+z)/(1+conj a*z)

private theorem move_denom {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1+conj a*z ≠ 0 := by
  have h₀ : ‖conj a*z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]; exact (mul_le_of_le_one_left (norm_nonneg z) ha.le).trans_lt hz
  intro hd; rw [show conj a*z = -1 by linear_combination hd, norm_neg, norm_one] at h₀; exact lt_irrefl _ h₀

private theorem norm_move_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖move a z‖ < 1 := by
  have hd : 0 < ‖1+conj a*z‖ := norm_pos_iff.mpr (move_denom ha hz)
  have hid : Complex.normSq (1+conj a*z)-Complex.normSq (a+z) =
      (1-Complex.normSq a)*(1-Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]; ring
  rw [move, norm_div, div_lt_one hd]
  apply (sq_lt_sq₀ (norm_nonneg _) hd.le).1
  rw [Complex.sq_norm, Complex.sq_norm]
  have hpos := mul_pos (show 0 < 1-Complex.normSq a by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a, ha])
    (show 0 < 1-Complex.normSq z by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z, hz])
  linarith

private theorem move_zero (a : ℂ) : move a 0 = a := by simp [move]

private theorem move_at_zero (a : ℂ) :
    HasDerivAt (move a) (((1-‖a‖^2 : ℝ) : ℂ)) 0 := by
  have hres : HasDerivAt (move a) (1-a*conj a) 0 := by
    change HasDerivAt ((fun z : ℂ => a+z) / (fun z : ℂ => 1+conj a*z)) _ 0
    simpa using ((hasDerivAt_id (0 : ℂ)).const_add a).div
      (((hasDerivAt_id (0 : ℂ)).const_mul (conj a)).const_add 1) (by simp)
  simpa [Complex.ofReal_sub, Complex.ofReal_pow, Complex.mul_conj'] using hres

private theorem cayley_magnitude {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) (h : ‖cayley a b‖ ≤ r) :
    b.re ≤ (1+r)/(1-r)*a.re := by
  have hden : 0 < ‖b+conj a‖ := norm_pos_iff.mpr (cayley_denom ha hb)
  rw [cayley, norm_div, div_le_iff₀ hden] at h
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr hden.le)).2 h
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm] at hsq
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, ← sub_eq_add_neg, ← sq] at hsq
  have hsq' : (b.re-a.re)^2 ≤ (r*(b.re+a.re))^2 := by
    nlinarith only [hsq, mul_le_of_le_one_left (sq_nonneg (b.im-a.im)) (show r^2 ≤ 1 by nlinarith)]
  have hlin := (le_abs_self (b.re-a.re)).trans
    ((sq_le_sq₀ (abs_nonneg _) (show 0 ≤ r*(b.re+a.re) by positivity)).1 (by simpa only [sq_abs] using hsq'))
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by linarith)).2 (by nlinarith only [hlin])

private theorem cayley_analytic {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (ha : 0 < a.re)
    (hf : DifferentiableOn ℂ f U) (hp : ∀ z ∈ U, 0 < (f z).re) :
    DifferentiableOn ℂ (fun z => cayley a (f z)) U :=
  (hf.sub_const a).div (hf.add_const (conj a)) (fun z hz => cayley_denom ha (hp z hz))

private theorem scale_mapsTo {R : ℝ} (hR : 0 < R) :
    MapsTo (fun v : ℂ => (R : ℂ)*v) (ball 0 1) (ball 0 R) := by
  intro v hv; apply mem_ball_zero_iff.2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hR

private theorem harnack_unit (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hp : ∀ z ∈ ball (0 : ℂ) 1, 0 < (f z).re) {w : ℂ} (hw : w ∈ ball 0 1) :
    (f w).re ≤ (1+‖w‖)/(1-‖w‖)*(f 0).re := by
  let g := fun z => cayley (f 0) (f z)
  have ha := hp 0 (mem_ball_self zero_lt_one)
  have hg : g 0 = 0 := by simp [g, cayley]
  have hb := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := g) (cayley_analytic ha hf hp)
    (fun z hz => by rw [hg, mem_closedBall, dist_zero_right]; exact (norm_cayley_lt_one ha (hp z hz)).le) hw
  rw [hg, dist_zero_right, dist_zero_right, div_self one_ne_zero, one_mul] at hb
  exact cayley_magnitude ha (hp w hw) (norm_nonneg _) (mem_ball_zero_iff.1 hw) hb

/-- Harnack's disk bound for the nonnegative real part of a holomorphic function. -/
theorem re_le_harnack (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hp : ∀ z ∈ ball (0 : ℂ) R, 0 ≤ (f z).re)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    (f z).re ≤ (R+‖z‖)/(R-‖z‖)*(f 0).re := by
  let K := (R+‖z‖)/(R-‖z‖); let w := z/(R : ℂ)
  have hzn := mem_ball_zero_iff.1 hz
  have hK : 0 < K := div_pos (add_pos_of_pos_of_nonneg hR (norm_nonneg _)) (sub_pos.mpr hzn)
  have hn : ‖w‖ = ‖z‖/R := by simp [w, Complex.norm_real, abs_of_pos hR]
  have hw : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by rw [hn]; exact (div_lt_one hR).2 hzn)
  have hmap := scale_mapsTo hR
  apply le_of_forall_pos_le_add; intro ε hε
  let t := ε/K; have ht : 0 < t := div_pos hε hK
  let g := fun v : ℂ => f ((R : ℂ)*v)+(t : ℂ)
  have h := harnack_unit g ((hf.comp (by fun_prop) hmap).add_const _)
    (fun v hv => by simp only [g, Complex.add_re, Complex.ofReal_re]; exact add_pos_of_nonneg_of_pos (hp _ (hmap hv)) ht) hw
  have hRw : (R : ℂ)*w = z := by dsimp [w]; field_simp [(by exact_mod_cast hR.ne' : (R : ℂ) ≠ 0)]
  have hratio : (1+‖w‖)/(1-‖w‖) = K := by rw [hn]; dsimp [K]; field_simp
  simp only [g, Complex.add_re, Complex.ofReal_re, hRw, mul_zero, hratio] at h
  rw [mul_add, show K*t = ε by dsimp [t]; field_simp] at h
  exact (le_add_of_nonneg_right ht.le).trans h

private theorem point_derivative_unit (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hp : ∀ z ∈ ball (0 : ℂ) 1, 0 < (f z).re) {w : ℂ} (hw : w ∈ ball 0 1) :
    ‖deriv f w‖ ≤ 2*(f w).re/(1-‖w‖^2) := by
  let u := move w; let g := fun z => cayley (f w) (f (u z))
  have hwn := mem_ball_zero_iff.1 hw; have ha := hp w hw
  have hu : MapsTo u (ball 0 1) (ball 0 1) := fun _ hz =>
    mem_ball_zero_iff.2 (norm_move_lt_one hwn (mem_ball_zero_iff.1 hz))
  have hg0 : g 0 = 0 := by simp [g, u, move_zero, cayley]
  have hSchwarz := Complex.norm_deriv_le_one_of_mapsTo_ball (f := g)
    ((cayley_analytic ha hf hp).comp (DifferentiableOn.div (by fun_prop) (by fun_prop)
      fun _ hz => move_denom hwn (mem_ball_zero_iff.1 hz)) hu)
    (fun z hz => by rw [hg0, mem_closedBall, dist_zero_right]; exact (norm_cayley_lt_one ha (hp (u z) (hu hz))).le)
    zero_lt_one
  have hcompU : HasDerivAt (fun z => f (u z)) (deriv f w * ((1-‖w‖^2 : ℝ) : ℂ)) 0 :=
    (show HasDerivAt f (deriv f w) (u 0) by simpa [u, move_zero] using (hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).comp 0 (move_at_zero w)
  have hcomp : HasDerivAt g ((((2*(f w).re : ℝ) : ℂ)⁻¹) * (deriv f w * ((1-‖w‖^2 : ℝ) : ℂ))) 0 := by
    have hAt : HasDerivAt (cayley (f w)) (((2*(f w).re : ℝ) : ℂ)⁻¹) (f (u 0)) := by simpa [u, move_zero] using cayley_at ha
    exact hAt.comp 0 hcompU
  change ‖deriv g 0‖ ≤ 1 at hSchwarz
  rw [hcomp.deriv, norm_mul, norm_inv, norm_mul] at hSchwarz
  have hw2 : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have htwo : 0 < 2*(f w).re := by positivity
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htwo, abs_of_pos hw2, ← div_eq_inv_mul] at hSchwarz
  exact (le_div_iff₀ hw2).2 (by simpa using (div_le_iff₀ htwo).1 hSchwarz)

private theorem derivative_unit (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hp : ∀ z ∈ ball (0 : ℂ) 1, 0 < (f z).re) {w : ℂ} (hw : w ∈ ball 0 1) :
    ‖deriv f w‖ ≤ 2*(f 0).re/(1-‖w‖)^2 := by
  have hr₁ : 0 < 1-‖w‖ := sub_pos.2 (mem_ball_zero_iff.1 hw)
  have hr₂ : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w, hr₁]
  calc
    _ ≤ 2*(f w).re/(1-‖w‖^2) := point_derivative_unit f hf hp hw
    _ ≤ 2*((1+‖w‖)/(1-‖w‖)*(f 0).re)/(1-‖w‖^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (harnack_unit f hf hp hw) (by norm_num)) hr₂.le
    _ = _ := by field_simp; ring

/-- The sharp derivative bound at radius (R) for a strictly positive real part. -/
theorem derivative_of_pos_re (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hp : ∀ z ∈ ball (0 : ℂ) R, 0 < (f z).re)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖deriv f z‖ ≤ 2*R*(f 0).re/(R-‖z‖)^2 := by
  let g := fun v : ℂ => f ((R : ℂ)*v); let w := z/(R : ℂ)
  have hz' := mem_ball_zero_iff.1 hz
  have hn : ‖w‖ = ‖z‖/R := by simp [w, Complex.norm_real, abs_of_pos hR]
  have hmap := scale_mapsTo hR
  have hbound := derivative_unit g (hf.comp (by fun_prop) hmap) (fun v hv => hp _ (hmap hv))
    (mem_ball_zero_iff.2 (by rw [hn]; exact (div_lt_one hR).2 hz'))
  have hD : HasDerivAt g (deriv f z * (R : ℂ)) w :=
    (show HasDerivAt f (deriv f z) ((R : ℂ)*w) by
      rw [show (R : ℂ)*w = z by dsimp [w]; field_simp [(by exact_mod_cast hR.ne' : (R : ℂ) ≠ 0)]]
      exact (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).comp w
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id w).const_mul (R : ℂ))
  rw [hD.deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, hn, show g 0 = f 0 by simp [g]] at hbound
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.2 hz'))).2
  have hcalc := (le_div_iff₀ (sq_pos_of_pos (sub_pos.2 ((div_lt_one hR).2 hz')))).1 hbound
  rw [show (1-‖z‖/R)^2 = (R-‖z‖)^2/R^2 by field_simp] at hcalc
  calc
    _ = (‖deriv f z‖*R*((R-‖z‖)^2/R^2))*R := by field_simp
    _ ≤ (2*(f 0).re)*R := mul_le_mul_of_nonneg_right hcalc hR.le
    _ = _ := by ring

/-- The same sharp bound for a nonnegative real part, by adding a positive
real constant and removing its arbitrarily small contribution. -/
theorem derivative_of_nonneg_re (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hp : ∀ z ∈ ball (0 : ℂ) R, 0 ≤ (f z).re)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖deriv f z‖ ≤ 2*R*(f 0).re/(R-‖z‖)^2 := by
  let B := (R-‖z‖)^2; have hB : 0 < B := sq_pos_of_pos (sub_pos.2 (mem_ball_zero_iff.1 hz))
  apply le_of_forall_pos_le_add; intro ε hε
  let t := ε*B/(2*R); have ht : 0 < t := by positivity
  have hh := derivative_of_pos_re (fun w => f w+(t : ℂ)) hR (hf.add_const (t : ℂ))
    (fun w hw => by simp only [Complex.add_re, Complex.ofReal_re]; linarith [hp w hw]) hz
  change ‖deriv (fun w => f w+(t : ℂ)) z‖ ≤ 2*R*(f 0+(t : ℂ)).re / B at hh
  rw [deriv_add_const, Complex.add_re, Complex.ofReal_re] at hh
  exact hh.trans_eq (show 2*R*((f 0).re+t)/B = 2*R*(f 0).re/B+ε by dsimp [t]; field_simp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositiveRealDerivative
