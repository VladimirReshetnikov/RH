import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredMollifierCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryUniformRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStripMollifierScore

/-! The retained primitive Mellin table uses the original detector's
plain and Möbius amplitudes at the common stored strip schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredRight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GeneratedExponentTables (count)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice)
open TwistThetaGammaStripChart (radius)
open TwistThetaOrdinaryStoredMollifierCap (indexed_suffix_cap_of_score)
open TwistThetaOrdinaryUniformRight (uniformSchedule lowerTime upperTime storedLogCap)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaRetainedStripMollifierScore (retained_unmarked_scores)
open TwistThetaStripGrid (origin denominator width height)
open RectangularGridIndex (last)
open TwistThetaWidthRefinedScores (widthPrecision)
open TwistThetaPrimitiveCatalogueWidth (selectorData selector)
open TwistChoiceSelection (parameters)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaDetectorGrid (meshFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def storedPolynomials (d Q o s t z Y C : PTm n) : PTm n × PTm n :=
  let J := uniformSchedule t z Y C
  let K := meshFactor t (coefficientCutoff t)
  let R := J.detectorRefinement
  let V := J.timeDenominator
  let S := pred (K*R)
  let H := J.upperTime*V
  let r := J.rowClock
  let M := radius Y+one
  let L := storedLogCap t J
  let j := thetaParity Q o
  let x := data Q o s
  (originPolynomial characterBody (S+H) J.columns d V j r x z M L r,
    originPolynomialSlice mobiusCharacterBody S H J.columns d V j r x z M L r)

/-- At every indexed strip point, the actual retained detector score
bounds the stored Möbius suffix. -/
theorem indexed_mollifier_cap (d Q o a g W s p₀ z Y b i : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (Q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (Q*W) g))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision Q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters Q a (selectorData Q g W s p₀ z)) ≐ zero) :
    let t := pw (Q*W) g
    let C := (Q*W)*(Q*W)+num 3
    let P := storedPolynomials d Q o s t z Y C
    let w := GaussianSquareGrid.node (origin Y) (denominator b) (width b) i
    Γ ⊢[PRAAx] bounded (evaluate P.2 w) C one := by
  intro t C P w
  let J := uniformSchedule t z Y C
  let E := lowerTime t Y
  let T := upperTime t Y
  let j := thetaParity Q o
  let x := data Q o s
  let R := J.detectorRefinement
  let r := J.rowClock
  have hE : Γ ⊢[PRAAx] le one E := by ipra_le! using [E, lowerTime]
  have hT : Γ ⊢[PRAAx] le two T := by ipra_le! using [T, upperTime]
  have wide : Γ ⊢[PRAAx] le (radius Y) (T+one) := by ipra_le! using [T, upperTime]
  have amp := (selected_amplitudes Q o s J.columns (Common.pos_of_one_le hQ) ho).andE₂
  exact (indexed_suffix_cap_of_score mobiusCharacterBody d Q g W z Y b i E T J.frozenPiClock j x
    hQ hW large hE hT wide hb hi (theta_parity_le_one Q o)) amp
    (fun live late => (retained_unmarked_scores d o Q a g W s p₀ r z
      (TwistThetaCommonChartSchedule.appendedColumns J.accuracyDenominator) R
      (num 4+GaussianCoefficientNameBounds.unit r) hQ ho hW size large live
      (le_add_right _ _) clock₀ late off).andE₂)

#print axioms indexed_mollifier_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredRight
