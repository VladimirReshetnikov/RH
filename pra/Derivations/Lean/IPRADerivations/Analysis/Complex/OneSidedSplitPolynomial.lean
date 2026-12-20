import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Local root counts of the split approximant in the one-sided argument

Replace any chosen factors by affine polynomials with the same modulus
on the outer circle. The maximum modulus principle bounds the resulting
polynomial at the center. Indices, rather than distinct root values,
record multiplicity.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSplitPolynomial

open Filter Metric Polynomial Set
open scoped BigOperators ComplexConjugate Topology

/-- The logarithmic derivative of a product of two functions, with the product written pointwise. -/
theorem logDeriv_pointwise_mul {f g : ℂ → ℂ} (z : ℂ) (hf : f z ≠ 0) (hg : g z ≠ 0)
    (hdf : DifferentiableAt ℂ f z) (hdg : DifferentiableAt ℂ g z) :
    logDeriv (fun w => f w*g w) z = logDeriv f z+logDeriv g z :=
  logDeriv_mul z hf hg hdf hdg

/-- The logarithmic derivative of a finite product, with the product written pointwise. -/
theorem logDeriv_pointwise_prod {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, f i z ≠ 0) (hd : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    logDeriv (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, logDeriv (f i) z := by
  simpa only [Finset.prod_fn] using logDeriv_prod hf hd

/-- The split approximant uses the supplied leading coefficient and indexed roots. -/
noncomputable def splitPolynomial {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading : ℂ) : Polynomial ℂ :=
  C leading * ∏ i ∈ s, (X - C (α i))

theorem eval_splitPolynomial {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading z : ℂ) :
    (splitPolynomial s α leading).eval z = leading * ∏ i ∈ s, (z - α i) := by
  simp [splitPolynomial,eval_prod]

/-- A split polynomial is nonzero exactly when its leading coefficient is
nonzero and the evaluation point avoids every listed root. -/
theorem eval_splitPolynomial_ne_zero_iff {ι : Type*} {s : Finset ι} {α : ι → ℂ} {lead z : ℂ} :
    (splitPolynomial s α lead).eval z ≠ 0 ↔ lead ≠ 0 ∧ ∀ i ∈ s, z ≠ α i := by
  simp only [eval_splitPolynomial, mul_ne_zero_iff, Finset.prod_ne_zero_iff, sub_ne_zero]

theorem leading_ne_zero_of_eval_ne_zero {ι : Type*} {s : Finset ι} {α : ι → ℂ} {lead z : ℂ}
    (hz : (splitPolynomial s α lead).eval z ≠ 0) : lead ≠ 0 :=
  (eval_splitPolynomial_ne_zero_iff.mp hz).1

/-- Each listed root contributes its actual pole to the logarithmic derivative. -/
theorem split_logDeriv {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading z : ℂ)
    (hlead : leading ≠ 0) (hz : ∀ i ∈ s, z ≠ α i) :
    logDeriv (fun w => (splitPolynomial s α leading).eval w) z =
      ∑ i ∈ s, (z-α i)⁻¹ := by
  simp_rw [eval_splitPolynomial]
  rw [logDeriv_const_mul _ _ hlead,
    logDeriv_pointwise_prod (f := fun i w => w-α i) (fun i hi => sub_ne_zero.mpr (hz i hi))
      (fun i _ => by fun_prop)]
  exact Finset.sum_congr rfl fun i _ => by simp [logDeriv_apply, one_div]

/-- At a point where the polynomial is nonzero, neither its leading coefficient
nor any of the affine factors vanishes. -/
theorem split_logDeriv_of_eval_ne_zero {ι : Type*} {s : Finset ι} {α : ι → ℂ} {lead z : ℂ}
    (hz : (splitPolynomial s α lead).eval z ≠ 0) :
    logDeriv (fun w => (splitPolynomial s α lead).eval w) z =
      ∑ i ∈ s, (z-α i)⁻¹ := by
  obtain ⟨hl,hn⟩ := eval_splitPolynomial_ne_zero_iff.mp hz
  exact split_logDeriv s α lead z hl hn

/-- A selected affine factor with the same norm as the original factor on the circle. -/
noncomputable def reflected (c : ℂ) (R : ℝ) (a z : ℂ) : ℂ :=
  ((R : ℂ)^2 - conj (a-c)*(z-c))/(R : ℂ)

private theorem reflected_boundary (c a z : ℂ) {R : ℝ} (hR : 0 < R)
    (hz : z ∈ sphere c R) : ‖reflected c R a z‖ = ‖z-a‖ := by
  have hr : ‖z-c‖ = R := by simpa [dist_eq_norm] using hz
  have eq : (R : ℂ)^2 - conj (a-c)*(z-c) = (z-c)*conj (z-a) := by
    rw [show (R : ℂ)^2 = (z-c)*conj (z-c) by rw [Complex.mul_conj', hr]]
    simp only [map_sub]; ring
  rw [reflected, eq, norm_div, norm_mul, Complex.norm_conj, hr,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, mul_div_cancel_left₀ _ hR.ne']

private theorem reflected_center (c a : ℂ) {R : ℝ} (hR : 0 < R) :
    ‖reflected c R a c‖ = R := by
  simp [reflected, pow_two, Complex.ofReal_ne_zero.2 hR.ne', Complex.norm_real, abs_of_pos hR]

/-- Replace the selected factors by their reflected affine polynomials. -/
noncomputable def reflectedProduct {ι : Type*} [DecidableEq ι] (s picked : Finset ι)
    (α : ι → ℂ) (leading c : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  leading * (∏ i ∈ s \ picked, (z-α i)) * ∏ i ∈ picked, reflected c R (α i) z

theorem reflected_norm {ι : Type*} [DecidableEq ι] (s picked : Finset ι) (α : ι → ℂ)
    (leading c : ℂ) (R : ℝ) (z : ℂ) :
    ‖reflectedProduct s picked α leading c R z‖ =
      ‖leading‖ * (∏ i ∈ s \ picked, ‖z-α i‖) * ∏ i ∈ picked, ‖reflected c R (α i) z‖ := by
  simp only [reflectedProduct,norm_mul,Complex.norm_prod]

private theorem split_norm_partition {ι : Type*} [DecidableEq ι] (s picked : Finset ι)
    (α : ι → ℂ) (leading z : ℂ) (hsubset : picked ⊆ s) :
    ‖(splitPolynomial s α leading).eval z‖ =
      ‖leading‖ * (∏ i ∈ s \ picked, ‖z-α i‖) * ∏ i ∈ picked, ‖z-α i‖ := by
  rw [eval_splitPolynomial,norm_mul,Complex.norm_prod,← Finset.prod_sdiff hsubset,mul_assoc]

/-- The reflected polynomial has the original maximum bound on the closed disk. -/
theorem reflected_bound {ι : Type*} [DecidableEq ι] (s picked : Finset ι) (α : ι → ℂ)
    (leading c : ℂ) {R M : ℝ} (hR : 0 < R) (hsubset : picked ⊆ s)
    (hbound : ∀ z ∈ sphere c R, ‖(splitPolynomial s α leading).eval z‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall c R) :
    ‖reflectedProduct s picked α leading c R z‖ ≤ M := by
  have hdiff : Differentiable ℂ (reflectedProduct s picked α leading c R) :=
    .mul (by fun_prop) (.fun_finsetProd fun i _ => by unfold reflected; fun_prop)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff.diffContOnCl
    (fun z hz => by
      simpa only [reflected_norm, reflected_boundary c _ z hR (frontier_ball_subset_sphere hz),
        split_norm_partition s picked α leading z hsubset]
        using hbound z (frontier_ball_subset_sphere hz)) ?_
  rwa [closure_ball c hR.ne']

theorem reflected_center_ge {ι : Type*} [DecidableEq ι] (s picked : Finset ι) (α : ι → ℂ)
    (leading c : ℂ) {R : ℝ} (hR : 0 < R) (hsubset : picked ⊆ s)
    (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R) :
    ‖(splitPolynomial s α leading).eval c‖ ≤ ‖reflectedProduct s picked α leading c R c‖ := by
  rw [split_norm_partition s picked α leading c hsubset, reflected_norm]
  simp only [reflected_center c _ hR]
  gcongr with i hi
  exact hinside i hi

/-- Translate the upper and lower bounds for the actual split polynomial to
a root count for any sublist of the indicated radius. -/
theorem root_count_bound {ι : Type*} (s picked : Finset ι) (α : ι → ℂ) (leading c : ℂ)
    {R r M L₀ : ℝ} (hR : 0 < R) (hr : 0 < r) (hL : 0 < L₀) (hsubset : picked ⊆ s)
    (hroot : ∀ i ∈ picked, ‖c - α i‖ ≤ r)
    (hbound : ∀ z ∈ sphere c R, ‖(splitPolynomial s α leading).eval z‖ ≤ M)
    (hcenter : L₀ ≤ ‖(splitPolynomial s α leading).eval c‖) :
    (picked.card : ℝ)*(1-r/R) ≤ Real.log (M/L₀) := by
  classical
  let v := ‖leading‖ * ∏ i ∈ s \ picked, ‖c - α i‖
  have hQc : v * R ^ picked.card ≤ M := by
    simpa only [reflected_norm, reflected_center c _ hR, Finset.prod_const] using
      reflected_bound s picked α leading c hR hsubset hbound (mem_closedBall_self hR.le)
  have hp : ‖(splitPolynomial s α leading).eval c‖ = v * ∏ i ∈ picked, ‖c - α i‖ :=
    split_norm_partition s picked α leading c hsubset
  have hv : 0 < v := pos_of_mul_pos_left (hp ▸ hL.trans_le hcenter)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hM : 0 < M := (mul_pos hv (pow_pos hR _)).trans_le hQc
  have hrprod : (∏ i ∈ picked, ‖c - α i‖) ≤ r ^ picked.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hroot
  have hsmall : L₀ ≤ M * (r / R) ^ picked.card := calc
    L₀ ≤ v * ∏ i ∈ picked, ‖c - α i‖ := hp ▸ hcenter
    _ ≤ v * r ^ picked.card := by gcongr
    _ = (v * R ^ picked.card) * (r / R) ^ picked.card := by rw [div_pow]; field_simp
    _ ≤ M * (r / R) ^ picked.card := by gcongr
  have hpR : 0 < r / R := div_pos hr hR
  have log_le := Real.log_le_log hL hsmall
  rw [Real.log_mul hM.ne' (pow_pos hpR _).ne', Real.log_pow] at log_le
  rw [Real.log_div hM.ne' hL.ne']
  have hweight := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpR) (Nat.cast_nonneg picked.card)
  linarith

/-- The two root caps in the local one-sided budget, with no degree factor.
The chosen indices for either cap can list roots with multiplicity. -/
theorem contour_root_caps {ι : Type*} (s outer inner : Finset ι) (α : ι → ℂ) (leading c : ℂ)
    (q j : ℕ) (houter : outer ⊆ s) (hinner : inner ⊆ s)
    (ho : ∀ i ∈ outer, ‖c - α i‖ ≤ 77/40)
    (hi : ∀ i ∈ inner, ‖c - α i‖ ≤ 117/64)
    (hbound : ∀ z ∈ sphere c (63/32), ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(j+8)^2)
    (hcenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval c‖) :
    (outer.card : ℝ) ≤ 45*Real.log (1600*(q : ℝ)*(j+8)^2) ∧
      (inner.card : ℝ) ≤ 14*Real.log (1600*(q : ℝ)*(j+8)^2) := by
  have harg : (200 * (q : ℝ) * ((j : ℝ) + 8) ^ 2) / (1 / 8) = 1600 * (q : ℝ) * (j + 8) ^ 2 := by ring
  have hO := root_count_bound s outer α leading c (R := 63/32) (r := 77/40) (L₀ := 1/8)
    (by norm_num) (by norm_num) (by norm_num) houter ho hbound hcenter
  have hI := root_count_bound s inner α leading c (R := 63/32) (r := 117/64) (L₀ := 1/8)
    (by norm_num) (by norm_num) (by norm_num) hinner hi hbound hcenter
  rw [harg] at hO hI; norm_num at hO hI
  exact ⟨by linarith, by linarith⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSplitPolynomial
