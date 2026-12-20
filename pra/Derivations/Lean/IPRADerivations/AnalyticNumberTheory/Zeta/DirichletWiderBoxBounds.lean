import IPRADerivations.Analysis.Complex.WiderBoxMargin
import IPRADerivations.AnalyticNumberTheory.Zeta.NonprincipalApproximantDiskBounds
import IPRADerivations.AnalyticNumberTheory.Zeta.PrincipalApproximantBounds

/-!
# Uniform upper bound for the wider Dirichlet boxes

The same explicit majorant applies to the nonprincipal Dirichlet function
and the pole-regularized principal function.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletWiderBoxBounds

open DirichletCharacter

private theorem mul_le_box_bound (q : ℕ) {B A : ℝ} (hA : A ≤ 256 * B ^ 2) :
    (q : ℝ) * A ≤ 256 * ((q : ℝ) + 1) * B ^ 2 := by
  calc
    _ ≤ (q : ℝ) * (256 * B ^ 2) :=
      mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
    _ ≤ ((q : ℝ) + 1) * (256 * B ^ 2) := by
      gcongr
      linarith
    _ = _ := by ring

/-- The wider-box magnitude bound for the regularized principal function. -/
theorem norm_principal_le (q : ℕ) [NeZero q] {H : ℝ} (hH : 0 ≤ H)
    {z : ℂ} (hre : (1 / 8 : ℝ) ≤ z.re) (hnorm : ‖z‖ ≤ H + 8) :
    ‖LFunctionTrivChar₁ q z‖ ≤ 256 * ((q : ℝ) + 1) * (H + 8) ^ 2 := by
  have h := PrincipalApproximantBounds.norm_principal_positive_half_plane q
    (by norm_num : (0 : ℝ) < 1 / 8) hre hnorm
  refine h.trans (mul_le_box_bound q ?_)
  nlinarith only [hH, sq_nonneg H]

/-- The wider-box magnitude bound for any nonprincipal character. -/
theorem norm_nonprincipal_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {H : ℝ} (hH : 0 ≤ H)
    {z : ℂ} (hre : (1 / 8 : ℝ) ≤ z.re) (hnorm : ‖z‖ ≤ H + 8) :
    ‖χ.LFunction z‖ ≤ 256 * ((q : ℝ) + 1) * (H + 8) ^ 2 := by
  have h := NonprincipalApproximantDiskBounds.norm_on_positive_half_plane χ hχ
    (by norm_num : (0 : ℝ) < 1 / 8) hre hnorm
  refine h.trans (mul_le_box_bound q ?_)
  nlinarith only [hH, sq_nonneg H]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletWiderBoxBounds

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxGridPrecision

open DirichletCharacter
open WiderBoxMargin (InWiderBox offset majorant)

theorem upper_inputs (L H : ℕ) {z : ℂ} (hz : InWiderBox L H z) :
    (1/8 : ℝ) ≤ z.re ∧ ‖z‖ ≤ (H : ℝ)+8 := by
  have hδ : 0 ≤ offset L := by unfold offset; positivity
  have hre : 1/2+offset L/2 ≤ z.re := hz.1
  have hpos : 0 ≤ z.re := by linarith
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hpos] at h
  constructor
  · linarith
  · linarith only [h,hz.2.1,hz.2.2]

/-- The common magnitude majorant applies to the actual principal function. -/
theorem principal_norm_le (q L H : ℕ) [NeZero q] {z : ℂ} (hz : InWiderBox L H z) :
    ‖LFunctionTrivChar₁ q z‖ ≤ (majorant q H : ℝ) := by
  obtain ⟨hre,hn⟩ := upper_inputs L H hz
  simpa only [majorant,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
    DirichletWiderBoxBounds.norm_principal_le q (Nat.cast_nonneg (α := ℝ) H) hre hn

/-- The common magnitude majorant applies to every nonprincipal character. -/
theorem nonprincipal_norm_le {q L H : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {z : ℂ} (hz : InWiderBox L H z) :
    ‖χ.LFunction z‖ ≤ (majorant q H : ℝ) := by
  obtain ⟨hre,hn⟩ := upper_inputs L H hz
  simpa only [majorant,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
    DirichletWiderBoxBounds.norm_nonprincipal_le χ hχ (Nat.cast_nonneg (α := ℝ) H) hre hn

/-- Combine the dyadic `z.re ≤ 2` margin with the Euler lower bound at `2 ≤ z.re`. -/
theorem full_margin_of_le_two (E : ℕ) (hE : 0 < E) (f : ℂ → ℂ)
    (hEuler : ∀ w : ℂ, 2 ≤ w.re → 1/2 ≤ ‖f w‖)
    {z : ℂ} (hle : z.re ≤ 2 → ((2 : ℝ)^E)⁻¹ ≤ ‖f z‖) :
    2 / ((2^(E+1) : ℕ) : ℝ) ≤ ‖f z‖ := by
  have hm : (2 : ℝ) / ((2^(E+1) : ℕ) : ℝ) = ((2 : ℝ)^E)⁻¹ := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have hp : (2 : ℝ)^E ≠ 0 := by positivity
    field_simp
  rw [hm]
  rcases _root_.le_total z.re 2 with h | h
  · exact hle h
  · refine _root_.le_trans ?_ (hEuler z h)
    rw [← one_div]
    have hb : (2 : ℝ)^1 ≤ (2 : ℝ)^E :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hE)
    exact one_div_le_one_div_of_le (by norm_num) (by simpa only [_root_.pow_one] using hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxGridPrecision
