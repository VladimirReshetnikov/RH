import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredMollifierCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryUniformRight

/-! The two stored Mellin factors use the original detector suffix caps.
Only the plain factor has a prefix before the first detector address. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredMellinBounds

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength)
open RectangularGridIndex (last)
open TwistChoiceSelection (parameters)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaCommonMellinPolynomialSlices (origin_polynomial_split)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGammaStripChart (radius)
open TwistThetaOrdinaryAmplitudes (plainBody)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaOrdinaryStoredMollifierCap (indexed_suffix_caps)
open TwistThetaOrdinaryUniformRight (lowerTime upperTime uniformSchedule storedLogCap storedPolynomials)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRightGammaUniformWindow (frozenClockCap)
open TwistThetaStripGrid (width height origin denominator)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The initial rows of the literal stored plain polynomial before the
first detector observation, with all common clocks unchanged. -/
def storedPlainPrefix (d t z Y C : PTm n) : PTm n :=
  let J := uniformSchedule t z Y C
  let K := meshFactor t (coefficientCutoff t)
  let S := pred (K*J.detectorRefinement)
  let r := J.rowClock
  originPolynomial plainBody S J.columns d J.timeDenominator one r zero z
    (radius Y+one) (storedLogCap t J) r

set_option maxHeartbeats 900000 in
/-- Adding the exact plain prefix bound pays the full plain factor,
and the Möbius factor keeps its detector suffix bound. -/
theorem stored_mellin_bounds_of_prefix (d q a g W s p₀ z Y b i A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let t := pw (q*W) g
    let C := (q*W)*(q*W)+num 3
    let point := GaussianSquareGrid.node (origin Y) (denominator b) (width b) i
    let P := storedPolynomials d t z Y C
    (Γ ⊢[PRAAx] bounded (evaluate (storedPlainPrefix d t z Y C) point) A one) →
    (Γ ⊢[PRAAx] bounded (evaluate P.1 point) (A+C) one ⋏ bounded (evaluate P.2 point) C one) := by
  intro t C point P headBound
  let E := lowerTime t Y
  let T := upperTime t Y
  let k := frozenClockCap (binaryLength (accuracyDenominator t)) Y E T z
  have hE : Γ ⊢[PRAAx] le one E := by ipra_le! using [E, lowerTime]
  have hT : Γ ⊢[PRAAx] le two T := by ipra_le! using [T, upperTime]
  have wide : Γ ⊢[PRAAx] le (radius Y) (T+one) := by ipra_le! using [T, upperTime]
  ipra_rcases indexed_suffix_caps d q a g W s p₀ z Y b i E T k hq hW size large hE hT wide hb hi clock₀ off
    as ⟨plain, mobius⟩
  let J := uniformSchedule t z Y C
  let S := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
  let H := J.upperTime*J.timeDenominator
  let r := J.rowClock
  have split := origin_polynomial_split (Γ := Γ) plainBody S H J.columns d J.timeDenominator
    one r zero z (radius Y+one) (storedLogCap t J) r point
  ipra_split
  · exact bound_congr split.eqSymm (.eqRefl _) (.eqRefl _) (bounded_sum_one headBound plain)
  · exact mobius

#print axioms stored_mellin_bounds_of_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredMellinBounds
