import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.DirichletRightStripMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.DirichletWiderBoxBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalRightGridCompleteness

/-!
# An explicit resolution for the literal report grids

The actual principal and nonprincipal character functions satisfy the
upper bound in the wider-box precision estimate. The Euler line pays
for the center of each disk and for the right half of the contour box.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxGridPrecision

open_ipra
open DirichletCharacter
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticBoxCover (InBox)
open NonprincipalExponentCoefficient (TableMatches)
open WiderBoxMargin (InWiderBox offset majorant majorant_pos precisionExponent resolution resolution_pos margin_le_two)
open DirichletRightStripMargin (half_le_norm_LFunction_of_two_le
  half_le_norm_regularized_principal_of_two_le)

private theorem upper_inputs (L H : ℕ) {z : ℂ} (hz : InWiderBox L H z) :
    (1/8 : ℝ) ≤ z.re ∧ ‖z‖ ≤ (H : ℝ)+8 := by
  have hδ : 0 ≤ WiderBoxMargin.offset L := by unfold WiderBoxMargin.offset; positivity
  have hre : 1/2+WiderBoxMargin.offset L/2 ≤ z.re := hz.1
  have hpos : 0 ≤ z.re := by linarith
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hpos] at h
  constructor
  · linarith
  · linarith only [h,hz.2.1,hz.2.2]

/-- The report's common magnitude majorant applies to the actual principal function. -/
theorem principal_norm_le (q L H : ℕ) [NeZero q] {z : ℂ} (hz : InWiderBox L H z) :
    ‖LFunctionTrivChar₁ q z‖ ≤ (majorant q H : ℝ) := by
  obtain ⟨hre,hn⟩ := upper_inputs L H hz
  simpa only [majorant,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
    DirichletWiderBoxBounds.norm_principal_le q (Nat.cast_nonneg (α := ℝ) H) hre hn

/-- The report's common magnitude majorant applies to every nonprincipal character. -/
theorem nonprincipal_norm_le {q L H : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {z : ℂ} (hz : InWiderBox L H z) :
    ‖χ.LFunction z‖ ≤ (majorant q H : ℝ) := by
  obtain ⟨hre,hn⟩ := upper_inputs L H hz
  simpa only [majorant,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
    DirichletWiderBoxBounds.norm_nonprincipal_le χ hχ (Nat.cast_nonneg (α := ℝ) H) hre hn

private theorem precision_pos (q L H : ℕ) (hL : 0 < L) : 0 < precisionExponent q L H := by
  unfold precisionExponent
  have hb : 1 < 2*majorant q H := by
    have hm := majorant_pos q H
    omega
  have h := Nat.clog_pos (by decide : 1 < 2) hb
  exact Nat.mul_pos (Nat.mul_pos (by decide) hL) h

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

/-- The principal grid at resolution `2^(E+1)` passes given a `2^(-E)` margin on `z.re ≤ 2`. -/
theorem principal_gridCertified_of_margin (q J L H E : ℕ) [NeZero q] (hL : 0 < L) (hE : 0 < E)
    (hHJ : H ≤ J+8)
    (hle : ∀ z, InBox L H z → z.re ≤ 2 → ((2 : ℝ)^E)⁻¹ ≤ ‖LFunctionTrivChar₁ q z‖) :
    PrincipalRightRationalGrid.GridCertified q J L H (2^(E+1)) :=
  PrincipalRightGridCompleteness.gridCertified_of_margin q J L H (2^(E+1)) hL (by positivity) hHJ
    (fun z hz => full_margin_of_le_two E hE _
      (fun _ hw => half_le_norm_regularized_principal_of_two_le q hw) (hle z hz))

/-- An arbitrary nonprincipal exponent-table grid passes at any term evaluating to `2^(E+1)`
given a `2^(-E)` margin on `z.re ≤ 2`. -/
theorem nonprincipal_holds_gridFormula_of_margin {k : ℕ} (C q h J L H D : PTm k) (e : Fin k → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hHJ : termValue H e ≤ termValue J e+8)
    (E : ℕ) (hE : 0 < E) (hd : termValue D e = 2^(E+1))
    (hle : ∀ z, InBox (termValue L e) (termValue H e) z → z.re ≤ 2 → ((2 : ℝ)^E)⁻¹ ≤ ‖χ.LFunction z‖) :
    naturalTerms.Holds (NonprincipalExponentGridFormula.gridFormula C q h J L H D) e := by
  let Q := termValue q e
  have hd' : 0 < termValue D e := by rw [hd]; positivity
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  apply (NonprincipalExponentGridFormula.holds_gridFormula_iff C q h J L H D e hQ hL hd').2
  refine NonprincipalRightGridCompleteness.gridCertified_of_margin C q h J L H D e χ hχ hh
    hrows hL hd' hHJ ?_
  rw [hd]
  intro z hz
  exact full_margin_of_le_two E hE _
    (fun _ hw => half_le_norm_LFunction_of_two_le χ hw) (hle z hz)

/-- The principal grid at the explicit report resolution passes every literal vertex test. -/
theorem principal_gridCertified (q J L H : ℕ) [NeZero q] (hL : 0 < L) (hHJ : H ≤ J+8)
    (hnz : ∀ z, InWiderBox L H z → LFunctionTrivChar₁ q z ≠ 0) :
    PrincipalRightRationalGrid.GridCertified q J L H (resolution q L H) :=
  principal_gridCertified_of_margin q J L H (precisionExponent q L H) hL (precision_pos q L H hL) hHJ
    (fun _ hz hle => margin_le_two q L H hL _ (differentiable_LFunctionTrivChar₁ q)
      (fun _ hw => principal_norm_le q L H hw)
      (fun _ hw _ => half_le_norm_regularized_principal_of_two_le q hw.ge) hnz hz hle)

/-- The arbitrary nonprincipal exponent-table grid passes at the explicit report resolution. -/
theorem nonprincipal_holds_gridFormula {k : ℕ} (C q h J L H : PTm k) (e : Fin k → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hHJ : termValue H e ≤ termValue J e+8)
    (hnz : ∀ z, InWiderBox (termValue L e) (termValue H e) z → χ.LFunction z ≠ 0) :
    naturalTerms.Holds (NonprincipalExponentGridFormula.gridFormula C q h J L H
      (num (resolution (termValue q e) (termValue L e) (termValue H e)))) e := by
  let Q := termValue q e
  let L' := termValue L e
  let H' := termValue H e
  exact nonprincipal_holds_gridFormula_of_margin C q h J L H _ e χ hχ hh hrows hL hHJ
    (precisionExponent Q L' H') (precision_pos Q L' H' hL)
    (by simpa only [resolution] using eval_numeral (resolution Q L' H') e)
    (fun _ hz hle => margin_le_two Q L' H' hL _ (differentiable_LFunction hχ)
      (fun _ hw => nonprincipal_norm_le χ hχ hw)
      (fun _ hw _ => half_le_norm_LFunction_of_two_le χ hw.ge) hnz hz hle)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxGridPrecision
