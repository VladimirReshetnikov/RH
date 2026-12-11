import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonMellinPolynomialSlices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightMollifierCut
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Removing a common prefix preserves the correspondence of the native
right mollifier sum and the single stored polynomial table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinRightSlice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFieldTactics (evaluate_canonical)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice origin_polynomial_split)
open GaussianGammaEulerHeadShift (shifted)
open TwistThetaMellinAffinePower (centered)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (originGrid gridBody)
open TwistThetaRightPhase (gridPhase gridData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem right_slice_distance (f : PTm 2) (start count N prime V j p x z q w B M L r A C D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) :
    let y := gridData q w B V
    let point := centered (shifted w B) B
    let raw := originGrid f gridPhase (start+count) N (succ prime) V j p x z y
    let rawHead := originGrid f gridPhase start N (succ prime) V j p x z y
    let full := evaluate (originPolynomial f (start+count) N prime V j p x z M L r) point
    let head := evaluate (originPolynomial f start N prime V j p x z M L r) point
    (Γ ⊢[PRAAx] distanceBounded raw full A D) →
    (Γ ⊢[PRAAx] distanceBounded rawHead head C D) →
    (Γ ⊢[PRAAx] distanceBounded (mollifierGrid f gridPhase start count N (succ prime) V j p x z y)
      (evaluate (originPolynomialSlice f start count N prime V j p x z M L r) point) (A+C) D) := by
  intro y point raw rawHead full head near headNear
  let body := gridBody f gridPhase
  let data := TwistThetaRightOriginGrid.gridData N (succ prime) V j p x z y
  let tail := mollifierGrid f gridPhase start count N (succ prime) V j p x z y
  let storedTail := evaluate (originPolynomialSlice f start count N prime V j p x z M L r) point
  have splitRaw := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) body start count data
  have splitStored := origin_polynomial_split (Γ := Γ) f start count N prime V j p x z M L r point
  have readRaw : Γ ⊢[PRAAx] qsub raw rawHead ≐ tail :=
    (qsub_congr splitRaw (.eqRefl rawHead)).eqTrans
      (qadd_sub_cancel rawHead tail (sum_canonical (offB body) count (pairT start data)))
  have readStored : Γ ⊢[PRAAx] qsub full head ≐ storedTail :=
    (qsub_congr splitStored (.eqRefl head)).eqTrans
      (qadd_sub_cancel head storedTail (evaluate_canonical _ _))
  exact distance_congr readRaw readStored (.eqRefl _) (.eqRefl _)
    (GaussianNamedDifference.difference_distance raw full rawHead head A C D hD near headNear)

#print axioms right_slice_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinRightSlice
