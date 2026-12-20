import IPRADerivations.Analysis.Complex.CoordinateLines
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import IPRADerivations.Analysis.Complex.OneSidedRemainder
import IPRADerivations.Analysis.Complex.Contours.OneSidedPoleAverage

/-!
# Truncating the poles of a regularized logarithmic derivative

On a separated contour, each truncated pole agrees with its reciprocal
distance. Distance at least `1/2` from one bounds the regularizer by two.
Both estimates apply to the vertical and horizontal sides.
-/

set_option autoImplicit false

open LeanProofs.IPRA.Analysis.Complex.CoordinateLines (continuous_horizontal_line)

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedLocalMajorant

open Metric Set
open scoped BigOperators
open OneSidedSplitPolynomial OneSidedRemainder OneSidedPoleAverage

/-- The source's integrand before multiplication by the smoothing kernel. -/
noncomputable def phi {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading δ z : ℂ) : ℂ :=
  -logDeriv (fun w => (splitPolynomial s α leading).eval w) z + δ/(z-1)

/-- The logarithmic derivative is continuous on any continuous path
avoiding the zeros. The extra pole at one matters only for nonzero charge. -/
theorem continuous_phi_comp {X ι : Type*} [TopologicalSpace X] {s : Finset ι} {α : ι → ℂ}
    {lead δ : ℂ} {w : X → ℂ} (hw : Continuous w)
    (hP : ∀ t, (splitPolynomial s α lead).eval (w t) ≠ 0)
    (hδ : δ = 0 ∨ ∀ t, w t ≠ 1) :
    Continuous (fun t => phi s α lead δ (w t)) := by
  let P := splitPolynomial s α lead
  have hc : Continuous (fun t => δ/(w t-1)) := by
    rcases hδ with rfl | hn
    · simp only [zero_div]
      exact continuous_const
    · exact continuous_const.div (hw.sub continuous_const) fun t => sub_ne_zero.mpr (hn t)
  simp only [phi, logDeriv_apply, Polynomial.deriv]
  exact ((P.derivative.continuous.comp hw).div (P.continuous.comp hw) hP).neg.add hc

/-- On a restricted path, only zeros or poles on that path matter. -/
theorem continuousOn_phi_comp {X ι : Type*} [TopologicalSpace X] {s : Finset ι} {α : ι → ℂ}
    {lead δ : ℂ} {w : X → ℂ} {S : Set X} (hw : ContinuousOn w S)
    (hP : ∀ t ∈ S, (splitPolynomial s α lead).eval (w t) ≠ 0)
    (hδ : δ = 0 ∨ ∀ t ∈ S, w t ≠ 1) :
    ContinuousOn (fun t => phi s α lead δ (w t)) S := by
  rw [continuousOn_iff_continuous_domRestrict] at hw ⊢
  exact continuous_phi_comp hw (fun t => hP _ t.2) (hδ.imp_right fun h t => h _ t.2)

theorem continuous_phi_of_avoids {X ι : Type*} [TopologicalSpace X] {s : Finset ι} {α : ι → ℂ}
    {lead δ : ℂ} {w : X → ℂ} (hw : Continuous w) (hL : lead ≠ 0)
    (hno : ∀ t, ∀ i ∈ s, w t ≠ α i) (h1 : ∀ t, w t ≠ 1) :
    Continuous (fun t => phi s α lead δ (w t)) :=
  continuous_phi_comp hw (fun t => eval_splitPolynomial_ne_zero_iff.mpr ⟨hL, hno t⟩) (.inr h1)

theorem continuous_phi_horizontal {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (leading δ : ℂ) (hL : leading ≠ 0) (t : ℝ) (ht : t ≠ 0)
    (hsep : ∀ i ∈ s, t ≠ (α i).im) :
    Continuous (fun x : ℝ => phi s α leading δ ⟨x,t⟩) :=
  continuous_phi_of_avoids (continuous_horizontal_line t) hL
    (fun _ i hi he => hsep i hi (congrArg Complex.im he)) (fun _ he => ht (congrArg Complex.im he))

/-- The unit bin at the source center stays within the radius paid by the local derivative estimate. -/
theorem unit_bin_distance {c z : ℂ} (hc : c.re = 2)
    (hz₁ : 1/4 ≤ z.re) (hz₂ : z.re ≤ 2) (ht : |z.im-c.im| ≤ 1/2) :
    ‖z-c‖ ≤ 233/128 := by
  have hre : |z.re-c.re| ≤ 7/4 := by
    rw [hc,abs_of_nonpos (sub_nonpos.2 hz₂)]
    linarith
  have hre₂ := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 hre
  have him₂ := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 ht
  simp only [sq_abs] at hre₂ him₂
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith

/-- Any bound by simple poles and a remainder gives the same truncated
majorant wherever the poles and the point one have sufficient clearance. -/
theorem phi_bounded_by_majorant {ι : Type*} {s picked : Finset ι} {α : ι → ℂ}
    {leading δ z : ℂ} {d η : ℝ} (hsub : picked ⊆ s) (hδ : ‖δ‖ ≤ 1) (hη : 0 < η)
    (hone : 1/2 ≤ ‖z-1‖) (hd : ∀ i ∈ s, η ≤ ‖z-α i‖)
    (hlog : (∀ i ∈ s, z ≠ α i) →
      ‖logDeriv (fun w => (splitPolynomial s α leading).eval w) z‖ ≤
        850*d + ∑ i ∈ picked, ‖z-α i‖⁻¹) :
    ‖phi s α leading δ z‖ ≤ leftMajorant picked α d η z := by
  have hP := hlog fun i hi => sub_ne_zero.1 (norm_pos_iff.1 (hη.trans_le (hd i hi)))
  have hreg : ‖δ/(z-1)‖ ≤ 2 := by
    rw [norm_div]
    exact (div_le_iff₀ (by linarith)).2 (by linarith)
  have hsum :
      (∑ i ∈ picked, truncatedPole (α i) η z) = ∑ i ∈ picked, ‖z-α i‖⁻¹ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [truncatedPole,max_eq_left (hd i (hsub hi))]
  have hPhi := norm_add_le (-logDeriv (fun w => (splitPolynomial s α leading).eval w) z) (δ/(z-1))
  rw [norm_neg] at hPhi
  unfold phi leftMajorant
  rw [hsum]
  linarith

/-- The local bound for the actual split polynomial and regularizer
on a retained left side. The same truncated terms enter the checked
weighted mesh cost. -/
theorem phi_bounded_by_left_majorant {ι : Type*} [DecidableEq ι]
    (s picked : Finset ι) (α : ι → ℂ) (leading δ c : ℂ) (q j : ℕ) (hq : 0 < q)
    {R η : ℝ} (hRlo : 123/64 < R) (hRhi : R < 77/40) (hsub : picked ⊆ s)
    (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R)
    (houtside : ∀ i ∈ s, i ∉ picked → R ≤ ‖c-α i‖)
    (hbound : ∀ z ∈ sphere c (63/32), ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(j+8)^2)
    (hcenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval c‖)
    {z : ℂ} (hz : ‖z-c‖ ≤ 233/128) (hzLeft : z.re ≤ 3/8)
    (hδ : ‖δ‖ ≤ 1) (hη : 0 < η) (hsep : ∀ i ∈ s, η ≤ |z.re-(α i).re|) :
    ‖phi s α leading δ z‖ ≤ leftMajorant picked α (Real.log (1600*(q : ℝ)*(j+8)^2)) η z := by
  refine phi_bounded_by_majorant hsub hδ hη ?_ ?_
    (split_logDeriv_850 s picked α leading c q j hq hRlo hRhi hsub hinside houtside hbound hcenter hz)
  · have t := Complex.abs_re_le_norm (z-1)
    rw [Complex.sub_re,Complex.one_re,abs_of_nonpos (by linarith)] at t
    linarith
  · intro i hi
    refine (hsep i hi).trans ?_
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z-α i)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedLocalMajorant
