import IPRADerivations.Analysis.Complex.Contours.OneSidedPoleQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftPoleGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour

/-!
# Reading the original signed unit-bin grid

The centered rational term gives the actual marked left abscissa and the
unit-bin ordinate. The rounded term pays a literal truncated pole at that
point, with less than one rounding unit of excess.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleGridReading

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open RetainedLeftPoleGrid (gridPoint poleAt)
open RetainedHorizontalContourGeometry (centered)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (qsub)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator read_report_divisions)
open RetainedRectangleRootSelection (physicalRoot)
open RetainedHorizontalContourFoldReading (read_centered_point)
open RetainedHorizontalContourKernelReading (horizontalPoint)
open RetainedHorizontalCostGridBounds (mesh_positive)
open RetainedHorizontalCostSample (rounded_cost_error)
open RetainedHorizontalPassingMark (valueRounding)
open StandardArithmetic (holds_le eval_mul eval_add eval_zero eval_succ)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardGaussian (readGaussian)
open StandardGaussianCoefficientError (read_qsub)
open QuarticTaylorApproximation (anchor)
open OneSidedLeftMesh (abscissa safetyRadius)
open OneSidedPoleAverage (truncatedPole)
open Set

variable {n : ℕ}

private theorem read_height_positive (R : PTm n) (e : Fin n → ℕ) :
    0 < termValue (reportHeightDivisions R) e := by
  have h := naturalTerms_sound (mesh_positive (Γ := []) R) e (by simp)
  exact (holds_le _ _ e).1 h

theorem read_grid_point (J j R N a i : PTm n) (top : Bool) (e : Fin n → ℕ)
    (hN : 0 < termValue N e) :
    readGaussian (gridPoint J j R N a i top) e =
      (⟨abscissa (termValue N e) (termValue a e),
          ordinate (termValue j e) (termValue (reportHeightDivisions R) e) (termValue i e) top⟩ : ℂ) -
        (anchor (termValue J e) : ℂ) := by
  let Q := reportHeightDivisions R
  let F := num 8*N
  let S := F*Q
  let U := F*(j*Q+i)
  have hQ : 0 < termValue Q e := read_height_positive R e
  have Nr : (0 : ℝ) < termValue N e := Nat.cast_pos.mpr hN
  have Qr : (0 : ℝ) < termValue Q e := Nat.cast_pos.mpr hQ
  have hS : 0 < termValue S e := by
    simp only [S, F, eval_mul, eval_numeral]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hN) hQ
  have x : (termValue ((two*N+a)*Q) e : ℝ)/termValue S e =
      abscissa (termValue N e) (termValue a e) := by
    simp only [S, F, abscissa, two, one, eval_mul, eval_numeral, eval_add, eval_succ, eval_zero,
      Nat.cast_mul, Nat.cast_add, Nat.cast_succ, Nat.cast_zero, Nat.cast_ofNat]
    field_simp [Nr.ne', Qr.ne']
    ring
  have t : (termValue U e : ℝ)/termValue S e =
      (termValue j e : ℝ)+(termValue i e : ℝ)/termValue Q e := by
    simp only [U, S, F, eval_mul, eval_add, eval_numeral,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    clear_value Q
    field_simp [Nr.ne', Qr.ne']
  change readGaussian (centered J ((two*N+a)*Q) S (if top then U else zero) (if top then zero else U)) e = _
  rw [read_centered_point _ _ _ _ _ e hS]
  congr 1
  apply Complex.ext
  · exact x
  · cases top <;> simp only [Bool.false_eq_true, ite_false, ite_true, horizontalPoint,
      ComplexQuarticTableReading.imaginaryArgument, ordinate, eval_zero, Nat.cast_zero,
      zero_sub, sub_zero, neg_div, t, Q]

/-- The rounded grid cost is an upper observation of the original
truncated pole with one unit of numerator error. -/
theorem read_rounded_pole (J j R N a i r : PTm n) (top : Bool) (e : Fin n → ℕ)
    (hN : 0 < termValue N e) :
    let P : ℂ := ⟨abscissa (termValue N e) (termValue a e),
      ordinate (termValue j e) (termValue (reportHeightDivisions R) e) (termValue i e) top⟩
    let actual := truncatedPole (physicalRoot r J e)
      (safetyRadius (termValue (LeanProofs.IPRA.Foundations.SequenceComposition.length R) e)) P
    let rounded := (termValue (poleAt J j R N a i r top) e : ℝ)/termValue (valueRounding R) e
    actual ≤ rounded ∧ rounded < actual+1/termValue (valueRounding R) e := by
  intro P actual rounded
  let W := valueRounding R
  let G := safetyDenominator R
  have hG : 0 < termValue G e := by
    simp only [G, safetyDenominator, eval_mul, eval_numeral, eval_succ]
    exact Nat.mul_pos (by decide) (Nat.succ_pos _)
  have hW : 0 < termValue W e := by
    simp only [W, valueRounding, eval_succ]
    exact Nat.succ_pos _
  have sample := rounded_cost_error W G (qsub (gridPoint J j R N a i top) r) e hG hW
  have ep : readGaussian (gridPoint J j R N a i top) e = P-(anchor (termValue J e) : ℂ) :=
    read_grid_point J j R N a i top e hN
  have diff : readGaussian (gridPoint J j R N a i top) e - readGaussian r e = P-physicalRoot r J e := by
    rw [ep, physicalRoot]
    abel
  simpa only [actual, rounded, poleAt, W, G, truncatedPole, read_qsub, diff,
    (read_report_divisions R zero zero zero e).2.2] using sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleGridReading
