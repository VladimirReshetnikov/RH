import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxCountedMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxGridPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.DirichletWiderBoxBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.DirichletRightStripMargin

/-!
# Literal contour grids at the Jensen resolution

The report's zero count replaces the larger Harnack exponent at every
active vertex. The same rational vertex guards and evaluators apply.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxCountedGridPrecision

open_ipra
open DirichletCharacter
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticBoxCover (InBox)
open NonprincipalExponentCoefficient (TableMatches)
open WiderBoxMargin (InWiderBox majorant majorant_pos)
open WiderBoxCountedMargin (precisionExponent resolution margin_le_two)
open WiderBoxGridPrecision (principal_gridCertified_of_margin nonprincipal_holds_gridFormula_of_margin)
open DirichletRightStripMargin (half_le_norm_LFunction_of_two_le
  half_le_norm_regularized_principal_of_two_le)

private theorem precision_pos (q L H : ℕ) : 0 < precisionExponent q L H := by
  unfold precisionExponent
  have hb : 1 < 2*majorant q H := by
    have hm := majorant_pos q H
    omega
  exact Nat.mul_pos (Nat.clog_pos (by decide : 1 < 2) hb) (by omega)

/-- The actual principal grid passes at the sharper Jensen resolution. -/
theorem principal_gridCertified (q J L H : ℕ) [NeZero q] (hL : 0 < L) (hHJ : H ≤ J+8)
    (hnz : ∀ z, InWiderBox L H z → LFunctionTrivChar₁ q z ≠ 0) :
    PrincipalRightRationalGrid.GridCertified q J L H (resolution q L H) :=
  principal_gridCertified_of_margin q J L H (precisionExponent q L H) hL (precision_pos q L H) hHJ
    (fun _ hz hle => margin_le_two q L H hL _ (differentiable_LFunctionTrivChar₁ q)
      (fun _ hw hn => by
        simpa only [majorant,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
          DirichletWiderBoxBounds.norm_principal_le q (Nat.cast_nonneg (α := ℝ) H) hw hn)
      (fun _ hw _ => half_le_norm_regularized_principal_of_two_le q hw.ge) hnz hz hle)

/-- The arbitrary nonprincipal grid passes for any term that reads as the Jensen resolution. -/
theorem nonprincipal_holds_gridFormula_at_resolution {k : ℕ} (C q h J L H D : PTm k) (e : Fin k → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hHJ : termValue H e ≤ termValue J e+8)
    (hd : termValue D e = resolution (termValue q e) (termValue L e) (termValue H e))
    (hnz : ∀ z, InWiderBox (termValue L e) (termValue H e) z → χ.LFunction z ≠ 0) :
    naturalTerms.Holds (NonprincipalExponentGridFormula.gridFormula C q h J L H D) e := by
  let Q := termValue q e
  let L' := termValue L e
  let H' := termValue H e
  exact nonprincipal_holds_gridFormula_of_margin C q h J L H D e χ hχ hh hrows hL hHJ
    (precisionExponent Q L' H') (precision_pos Q L' H')
    (by simpa only [resolution] using hd)
    (fun _ hz hle => margin_le_two Q L' H' hL _ (differentiable_LFunction hχ)
      (fun _ hw hn => by
        simpa only [majorant,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
          DirichletWiderBoxBounds.norm_nonprincipal_le χ hχ (Nat.cast_nonneg (α := ℝ) H') hw hn)
      (fun _ hw _ => half_le_norm_LFunction_of_two_le χ hw.ge) hnz hz hle)

/-- The same grid at the literal numeral for the sharper Jensen resolution. -/
theorem nonprincipal_holds_gridFormula {k : ℕ} (C q h J L H : PTm k) (e : Fin k → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hHJ : termValue H e ≤ termValue J e+8)
    (hnz : ∀ z, InWiderBox (termValue L e) (termValue H e) z → χ.LFunction z ≠ 0) :
    naturalTerms.Holds (NonprincipalExponentGridFormula.gridFormula C q h J L H
      (num (resolution (termValue q e) (termValue L e) (termValue H e)))) e :=
  nonprincipal_holds_gridFormula_at_resolution _ _ _ _ _ _ _ e χ hχ hh hrows hL hHJ
    (eval_numeral _ _) hnz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxCountedGridPrecision
