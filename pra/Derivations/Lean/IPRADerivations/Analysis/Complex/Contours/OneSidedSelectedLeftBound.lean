import IPRADerivations.Analysis.Complex.Contours.OneSidedLeftMesh
import IPRADerivations.Analysis.Complex.Contours.OneSidedLocalMajorant
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The actual regularized logarithmic derivative on a selected left line

The weighted mesh test uses bounded pole majorants. On its separated
line these majorants dominate the actual logarithmic derivative in
every unit bin. The original weighted budget therefore applies to the
same split polynomial on that line.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSelectedLeftBound

open MeasureTheory Metric Set OneSidedSplitPolynomial OneSidedPoleAverage
open OneSidedLocalMajorant OneSidedLeftMesh
open scoped Interval BigOperators

/-- A unit bin on the retained line pays the actual norm of the regularized
logarithmic derivative from the same bin cost used in mesh selection. -/
theorem integral_phi_le_binCost {ι : Type*} [DecidableEq ι]
    (s picked : Finset ι) (α : ι → ℂ) (leading δ c : ℂ) (q j : ℕ) (hq : 0 < q)
    {R η : ℝ} (hRlo : 123/64 < R) (hRhi : R < 77/40) (hsub : picked ⊆ s)
    (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R)
    (houtside : ∀ i ∈ s, i ∉ picked → R ≤ ‖c-α i‖)
    (hbound : ∀ z ∈ sphere c (63/32), ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(j+8)^2)
    (hcenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval c‖)
    (x u : ℝ) (hx : x ∈ window) (hc : c.re = 2) (hc' : c.im = u+1/2)
    (hδ : ‖δ‖ ≤ 1) (hη : 0 < η) (hsep : ∀ i ∈ s, η ≤ |x-(α i).re|) :
    (∫ t in u..(u+1), ‖phi s α leading δ ⟨x,t⟩‖) ≤
      binCost picked α u (Real.log (1600*(q : ℝ)*(j+8)^2)) η x := by
  let w := fun t : ℝ => (⟨x,t⟩ : ℂ)
  let d := Real.log (1600*(q : ℝ)*(j+8)^2)
  have hw : Continuous w := continuous_vertical_line x
  have hno (t : ℝ) (i : ι) (hi : i ∈ s) : w t-α i ≠ 0 := by
    have hb := Complex.abs_re_le_norm (w t-α i)
    change |x-(α i).re| ≤ ‖w t-α i‖ at hb
    exact norm_pos_iff.1 (hη.trans_le ((hsep i hi).trans hb))
  have h1 (t : ℝ) : w t-1 ≠ 0 := by
    intro eq
    have he := congrArg Complex.re (sub_eq_zero.1 eq)
    change x = 1 at he
    have hX := hx.2
    norm_num [he] at hX
  have hleading := leading_ne_zero_of_eval_ne_zero
    (norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1/8).trans_le hcenter))
  have hΦ (t : ℝ) : phi s α leading δ (w t) =
      -(∑ i ∈ s, (w t-α i)⁻¹)+δ/(w t-1) := by
    rw [phi,split_logDeriv _ _ _ _ hleading (fun i hi => sub_ne_zero.1 (hno t i hi))]
  have hΦc : Continuous (fun t => ‖phi s α leading δ (w t)‖) := by
    simp_rw [hΦ]
    refine ((continuous_finsetSum s fun i hi => (hw.sub continuous_const).inv₀
      (fun t => hno t i hi)).neg.add (continuous_const.div (hw.sub continuous_const) h1)).norm
  have hmc : Continuous (fun t => leftMajorant picked α d η (w t)) :=
    (continuous_leftMajorant picked α d hη).comp hw
  refine intervalIntegral.integral_mono_on (by linarith) (hΦc.intervalIntegrable _ _) (hmc.intervalIntegrable _ _) ?_
  intro t ht
  have hd : ‖w t-c‖ ≤ 233/128 := by
    refine unit_bin_distance hc hx.1 (by linarith [hx.2]) ?_
    apply abs_le.2
    rw [hc']
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact phi_bounded_by_left_majorant s picked α leading δ c q j hq hRlo hRhi hsub hinside houtside
    hbound hcenter hd hx.2 hδ hη hsep

/-- The same mesh vertex controls the actual weighted left-bin integrals
with the original factor (2800). The disk and root data are shared
with the pointwise and root-count receivers. -/
theorem select_weighted_phi_bound {ι β : Type*} [DecidableEq ι]
    (s : Finset ι) (bins : Finset β) (picked : β → Finset ι)
    (α : ι → ℂ) (leading δ : ℂ) (q J Y : ℕ) (hq : 0 < q) (hδ : ‖δ‖ ≤ 1)
    (bottom weight : β → ℝ) (index : β → ℕ) (radius : β → ℝ) (center : β → ℂ)
    (hw : ∀ b ∈ bins, 0 ≤ weight b)
    (hlo : ∀ b ∈ bins, 123/64 < radius b) (hhi : ∀ b ∈ bins, radius b < 77/40)
    (hsub : ∀ b ∈ bins, picked b ⊆ s)
    (hinside : ∀ b ∈ bins, ∀ i ∈ picked b, ‖center b-α i‖ ≤ radius b)
    (houtside : ∀ b ∈ bins, ∀ i ∈ s, i ∉ picked b → radius b ≤ ‖center b-α i‖)
    (hcre : ∀ b ∈ bins, (center b).re = 2)
    (hcim : ∀ b ∈ bins, (center b).im = bottom b+1/2)
    (hbound : ∀ b ∈ bins, ∀ z ∈ sphere (center b) (63/32),
      ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(index b+8)^2)
    (hcenter : ∀ b ∈ bins, (1/8 : ℝ) ≤ ‖(splitPolynomial s α leading).eval (center b)‖) :
    let N := meshDivisions s.card J Y
    ∃ i ≤ N, (∀ j ∈ s, safetyRadius s.card < |abscissa N i-(α j).re|) ∧
      (∑ b ∈ bins, weight b*(∫ t in bottom b..(bottom b+1),
        ‖phi s α leading δ ⟨abscissa N i,t⟩‖)) ≤
          2800*(∑ b ∈ bins, weight b*Real.log (1600*(q : ℝ)*(index b+8)^2)) := by
  dsimp only
  let N := meshDivisions s.card J Y
  let d := fun b => Real.log (1600*(q : ℝ)*(index b+8)^2)
  have hd (b : β) (_ : b ∈ bins) : 1 ≤ d b :=
    OneSidedRemainder.disk_log_ge_one q (index b) hq
  have hn (b : β) (hb : b ∈ bins) : ((picked b).card : ℝ) ≤ 45*d b :=
    (contour_root_caps s (picked b) ∅ α leading (center b) q (index b) (hsub b hb)
      (Finset.empty_subset _) (fun i hi => (hinside b hb i hi).trans (hhi b hb).le)
      (by simp) (hbound b hb) (hcenter b hb)).1
  obtain ⟨i,hi,hs,hcost⟩ := select_computed_weighted_abscissa s bins picked α bottom weight d hw hd hn hsub J Y
  refine ⟨i,hi,hs,?_⟩
  have hx := abscissa_mem (N := N) (by unfold N meshDivisions; positivity) hi
  refine (Finset.sum_le_sum (s := bins) fun b hb => mul_le_mul_of_nonneg_left ?_ (hw b hb)).trans hcost
  exact integral_phi_le_binCost s (picked b) α leading δ (center b) q (index b) hq (hlo b hb) (hhi b hb)
    (hsub b hb) (hinside b hb) (houtside b hb) (hbound b hb) (hcenter b hb)
    (abscissa N i) (bottom b) hx (hcre b hb) (hcim b hb) hδ (safetyRadius_pos _)
    (fun j hj => (hs j hj).le)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSelectedLeftBound
