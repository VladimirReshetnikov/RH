import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import IPRADerivations.Analysis.Complex.TaylorDisk

/-!
# Right-hand rectangle for Taylor estimates

The sampling box lies in the rectangle covered by the inner Taylor disk
when its height is at most `J + 8`. At positive scale it contains the
vertical segment with real part two.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

namespace ComplexQuarticBoxCover

open QuarticTaylorApproximation (anchor innerRadius mem_inner_disk_of_rectangle)

/-- The positive real offset in the one-sided endpoint. -/
noncomputable def left (L : ℕ) : ℝ := 1/2 + 1/(16*(L : ℝ))

/-- The closed right-hand box used for the sampling grid. -/
def InBox (L H : ℕ) (z : ℂ) : Prop :=
  left L ≤ z.re ∧ z.re ≤ 4 ∧ |z.im| ≤ (H : ℝ)

theorem half_le_left (L : ℕ) : 1/2 ≤ left L := by
  unfold left
  apply le_add_of_nonneg_right
  positivity

/-- The denominator schedule uses this uniform norm bound on the box. -/
theorem box_norm {L H : ℕ} {z : ℂ} (h : InBox L H z) : ‖z‖ ≤ (H : ℝ)+4 := by
  have hre : 0 ≤ z.re := by linarith [h.1, half_le_left L]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg hre]
  linarith [h.2.1,h.2.2]

theorem InBox.re_lower {L H : ℕ} {z : ℂ} (hz : InBox L H z) : 1/32 ≤ z.re :=
  (by norm_num : (1 : ℝ)/32 ≤ 1/2).trans ((half_le_left L).trans hz.1)

theorem InBox.height {L H J : ℕ} {z : ℂ} (hz : InBox L H z) (hHJ : H ≤ J+8) :
    |z.im| ≤ (J : ℝ)+8 :=
  hz.2.2.trans (by exact_mod_cast hHJ)

theorem InBox.mem_inner_disk {L H J : ℕ} {z : ℂ} (hz : InBox L H z) (hHJ : H ≤ J+8) :
    ‖z-(anchor J : ℂ)‖ ≤ innerRadius J :=
  mem_inner_disk_of_rectangle J hz.re_lower hz.2.1 (hz.height hHJ)

theorem inBox_eq_reProdIm (L H : ℕ) :
    {z : ℂ | InBox L H z} = Complex.reProdIm (Set.Icc (left L) 4) (Set.Icc (-(H : ℝ)) H) := by
  ext z
  simp only [Set.mem_ofPred_eq, InBox, Complex.mem_reProdIm, Set.mem_Icc, abs_le, and_assoc]

theorem isCompact_box (L H : ℕ) : IsCompact {z : ℂ | InBox L H z} := by
  rw [inBox_eq_reProdIm]
  exact isCompact_Icc.reProdIm isCompact_Icc

/-- Any positive numerator can be used to express a uniform lower bound
on the norm of a continuous function without zeros on the rectangle. -/
theorem exists_scaled_margin {L H : ℕ} {F : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hf : Continuous F) (h : ∀ z, InBox L H z → F z ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ z, InBox L H z → a/(D : ℝ) ≤ ‖F z‖ := by
  obtain ⟨δ, hδ, lower⟩ := (isCompact_box L H).exists_forall_le' hf.norm.continuousOn
    (fun z hz => norm_pos_iff.mpr (h z hz))
  obtain ⟨D, hD⟩ := exists_nat_gt (a/δ)
  have hD' := (div_pos ha hδ).trans hD
  have hdiv : a/(D : ℝ) ≤ δ := (div_le_iff₀ hD').2
    (by simpa only [_root_.mul_comm δ] using ((div_lt_iff₀ hδ).1 hD).le)
  exact ⟨D, Nat.cast_pos.1 hD', fun z hz => hdiv.trans (lower z hz)⟩

end ComplexQuarticBoxCover

namespace PrincipalRightGridCompleteness

open ComplexQuarticBoxCover (InBox exists_scaled_margin)

/-- A margin of `2/D` and approximation error at most `1/(4D)` pay the `1/D` vertex guard. -/
theorem vertex_margin_of_approx {D : ℕ} {v w : ℂ} (hm : 2/(D : ℝ) ≤ ‖w‖)
    (he : ‖v-w‖ ≤ 1/(4*(D : ℝ))) : 1/(D : ℝ) ≤ ‖v‖ := by
  have hn := norm_sub_norm_le w v
  rw [norm_sub_rev] at hn
  have h' : (0 : ℝ) ≤ 1/(D : ℝ) := by positivity
  have hscale : (2 : ℝ)/D - 1/(4*(D : ℝ)) ≥ 1/(D : ℝ) := by
    rw [show (2 : ℝ)/D - 1/(4*(D : ℝ)) = (7/4)*(1/(D : ℝ)) by ring]
    linarith only [h']
  linarith only [hscale,he,hm,hn]

/-- A family of tests detects nonvanishing on a compact rectangle if
passing yields a positive margin and a margin of `2/D` suffices to pass. -/
theorem exists_certificate_iff_zero_free {L H : ℕ} {F : ℂ → ℂ}
    (test : ℕ → Prop) (hF : Continuous F)
    (sound : ∀ D : ℕ, 0 < D → test D → ∀ z, InBox L H z → 1/(2*(D : ℝ)) ≤ ‖F z‖)
    (complete : ∀ D : ℕ, 0 < D → (∀ z, InBox L H z → 2/(D : ℝ) ≤ ‖F z‖) → test D) :
    (∃ D, 0 < D ∧ test D) ↔ ∀ z, InBox L H z → F z ≠ 0 := by
  constructor
  · rintro ⟨D,hD,pass⟩ z hz
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (sound D hD pass z hz))
  · intro h
    obtain ⟨D,hD,hm⟩ := exists_scaled_margin (by norm_num : (0 : ℝ) < 2) hF h
    exact ⟨D,hD,complete D hD hm⟩

end PrincipalRightGridCompleteness

namespace PrincipalRightBoxGrid

open ComplexQuarticBoxCover

theorem convex_inBox (L H : ℕ) : Convex ℝ {x : ℂ | InBox L H x} := by
  rw [inBox_eq_reProdIm, ← convexHull_eq_self, Complex.convexHull_reProdIm,
    (convex_Icc _ _).convexHull_eq, (convex_Icc _ _).convexHull_eq]

/-- A uniform derivative bound on the Taylor rectangle controls all
differences between points of the right-hand box. -/
theorem norm_box_change_of_deriv_le {L H : ℕ} {F : ℂ → ℂ} {C : ℝ}
    (hF : Differentiable ℂ F)
    (hC : ∀ x : ℂ, 1/32 ≤ x.re → x.re ≤ 4 → |x.im| ≤ (H : ℝ)+8 → ‖deriv F x‖ ≤ C)
    {z w : ℂ} (hz : InBox L H z) (hw : InBox L H w) :
    ‖F z - F w‖ ≤ C * ‖z-w‖ :=
  (convex_inBox L H).norm_image_sub_le_of_norm_deriv_le (fun x _ => hF x)
    (fun x (hx : InBox L H x) => hC x hx.re_lower hx.2.1 (InBox.height hx (Nat.le_add_right H 8))) hw hz

end PrincipalRightBoxGrid

namespace QuarticTaylorContour

/-- The right cutoff is strictly before the Euler line when `L` is positive. -/
theorem cutoff_lt_two (L : ℕ) (hL : 0 < L) : ComplexQuarticBoxCover.left L < 2 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hden : (16 : ℝ) ≤ 16*L := by linarith
  have hb := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) hden
  unfold ComplexQuarticBoxCover.left
  linarith

theorem inBox_two {L H : ℕ} (hL : 0 < L) {t : ℝ} (ht : |t| ≤ (H : ℝ)) :
    ComplexQuarticBoxCover.InBox L H ⟨2,t⟩ :=
  ⟨(cutoff_lt_two L hL).le,by norm_num,ht⟩

end QuarticTaylorContour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
