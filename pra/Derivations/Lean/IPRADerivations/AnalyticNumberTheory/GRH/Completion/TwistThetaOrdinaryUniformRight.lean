import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredRightProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGammaUniformWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightVertex
import IPRADerivations.Core.LogicTactics

/-! One stored polynomial pair and one clock serve every right-edge
vertex of the ordinary strip. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryUniformRight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianAffineExponentialFold (polynomial_fold_length)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaIntegralCutoffs (top)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength)
open RectangularGridIndex (index)
open TwistChoiceCount (gammaExponent)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGammaFrozenCompact (timeDenominator)
open TwistThetaGammaStripChart (radius factorHeight)
open TwistThetaMellinAffinePower (centered)
open TwistThetaMellinFrozenPower (cutoff)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody)
open TwistThetaOrdinaryRightGammaChart (phaseShift)
open TwistThetaOrdinaryRightGammaFactor (compactIndex factorObservation frozenPiClock)
open TwistThetaOrdinaryRightMeshPolynomial (sharedLogCap)
open TwistThetaOrdinaryRightMeshSchedule (Schedule accuracyDenominator cutoffDemand scheduleOnWindow)
open TwistThetaOrdinaryRightVertex (right_at_row)
open TwistThetaOrdinaryStoredRightProduct (polynomialRowFloor stored_right_product)
open TwistThetaRightGammaUniformWindow (lowerEndpointCap upperEndpointCap frozenClockCap endpoint_caps frozen_clock_cap)
open TwistThetaStripGrid (origin denominator denominator_positive width height imaginaryNumerator)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowerTime (t h : PTm n) : PTm n :=
  -- Pay the inverse square root at the even Mellin endpoint on this same mesh.
  let P := num 120*cutoffDemand t
  two+(cutoffDemand t+P*P)+lowerEndpointCap (binaryLength (accuracyDenominator t)) h

theorem lower_cutoff_paid (t h : PTm n) : Γ ⊢[PRAAx] le (cutoffDemand t) (lowerTime t h) :=
  le_trans (le_add_right _ _) (le_trans (le_add_left _ two) (le_add_right _ _))

theorem square_cutoff_paid (t h : PTm n) :
    let P := num 120*cutoffDemand t
    Γ ⊢[PRAAx] le (P*P) (lowerTime t h) := by
  intro P
  exact le_trans (le_add_left _ _) (le_trans (le_add_left _ two) (le_add_right _ _))

def upperTime (t h : PTm n) : PTm n :=
  num 16+cutoffDemand t+upperEndpointCap (binaryLength (accuracyDenominator t)) h+radius h

def uniformSchedule (t z h C : PTm n) : Schedule n :=
  let a := binaryLength (accuracyDenominator t)
  let E := lowerTime t h
  let T := upperTime t h
  let k := frozenClockCap a h E T z
  scheduleOnWindow t z h E T k (polynomialRowFloor t z h E T k C) zero

def storedLogCap (t : PTm n) (J : Schedule n) : PTm n :=
  let K := meshFactor t (coefficientCutoff t)
  let R := J.detectorRefinement
  let V := J.timeDenominator
  sharedLogCap (pred (K*R)) (J.upperTime*V) V K t R

def storedDegree (t z h C : PTm n) : PTm n :=
  let J := uniformSchedule t z h C
  cutoff (radius h+one) (storedLogCap t J) J.rowClock

/-- The polynomial bodies depend on the strip height and the detector,
with no parameter from the finite vertex grid. -/
def storedPolynomials (d t z h C : PTm n) : PTm n × PTm n :=
  let J := uniformSchedule t z h C
  let K := meshFactor t (coefficientCutoff t)
  let R := J.detectorRefinement
  let V := J.timeDenominator
  let S := pred (K*R)
  let H := J.upperTime*V
  let r := J.rowClock
  let M := radius h+one
  let L := storedLogCap t J
  (originPolynomial plainBody (S+H) J.columns d V one r zero z M L r,
    originPolynomialSlice mobiusBody S H J.columns d V one r zero z M L r)

theorem stored_lengths (d t z h C : PTm n) :
    let P := storedPolynomials d t z h C
    let L := succ (storedDegree t z h C)
    Γ ⊢[PRAAx] (length P.1 ≐ L) ⋏ (length P.2 ≐ L) := by
  intro P L
  ipra_split
  · exact polynomial_fold_length _ _ _ _
  · exact polynomial_fold_length _ _ _ _

/-- The common time window and frozen Pi clock pay the native demands at
any right point of the strip. -/
theorem right_window_payments_for_parity (t z Y D j : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (zabs B) (Y*D))
    (hj : Γ ⊢[PRAAx] le j one) :
    let a := binaryLength (accuracyDenominator t)
    let E := lowerTime t Y
    let T := upperTime t Y
    let k := frozenClockCap a Y E T z
    let b := compactIndex a Y D j B
    Γ ⊢[PRAAx] le two E ⋏ le (num 16) T ⋏ le (cutoffDemand t) E ⋏ le (cutoffDemand t) T ⋏
      le (timeDenominator b (num 4) (radius Y)) E ⋏ le (top b (num 4) (radius Y)) T ⋏
      le (frozenPiClock a Y D j E T z B) k := by
  intro a E T k b
  ipra_rcases (endpoint_caps a Y D j B hD hB hj) as ⟨gammaE, gammaT⟩
  ipra_split!
  · exact le_trans (le_add_right _ _) (le_add_right _ _)
  · ipra_le! using [T, upperTime]
  · exact lower_cutoff_paid t Y
  · ipra_le! using [T, upperTime]
  · exact le_trans gammaE (le_add_left _ _)
  · have upper : Γ ⊢[PRAAx] le (upperEndpointCap a Y) T := by ipra_le! using [T, a, upperTime]
    exact le_trans gammaT upper
  · exact frozen_clock_cap a Y D j E T z B hD hB hj

theorem right_window_payments (t z Y D : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (zabs B) (Y*D)) :
    let a := binaryLength (accuracyDenominator t)
    let E := lowerTime t Y
    let T := upperTime t Y
    let k := frozenClockCap a Y E T z
    let b := compactIndex a Y D one B
    Γ ⊢[PRAAx] le two E ⋏ le (num 16) T ⋏ le (cutoffDemand t) E ⋏ le (cutoffDemand t) T ⋏
      le (timeDenominator b (num 4) (radius Y)) E ⋏ le (top b (num 4) (radius Y)) T ⋏
      le (frozenPiClock a Y D one E T z B) k :=
  right_window_payments_for_parity t z Y D one B hD hB (le_refl one)

set_option maxHeartbeats 900000 in
/-- At every indexed right vertex, the same stored product approximates
the square of the ordinary Gamma factor at its original clock. -/
theorem right_product_at_vertex (d t z Y b y C : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b)
    (hy : Γ ⊢[PRAAx] le y (height Y b)) :
    let D := denominator b
    let B := imaginaryNumerator Y b y
    let point := GaussianSquareGrid.node (origin Y) D (width b) (index (width b) (width b) y)
    let P := storedPolynomials d t z Y C
    let G := factorObservation (binaryLength (accuracyDenominator t)) Y D one B
    (Γ ⊢[PRAAx] bounded (evaluate P.2 point) C one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (evaluate P.1 point) (evaluate P.2 point)) (qmul G G) (num 25) t ⋏
      lower G one (pw two (gammaExponent (factorHeight Y)))) := by
  intro D B point P G cap
  let a := binaryLength (accuracyDenominator t)
  let E := lowerTime t Y
  let T := upperTime t Y
  let k := frozenClockCap a Y E T z
  let u := centered (shifted (phaseShift D B) D) D
  ipra_rcases (right_at_row Y b y hb hy) as ⟨hB, query⟩
  have hD := denominator_positive b hb
  ipra_rcases (right_window_payments t z Y D B hD hB) as ⟨hE, hT, head, tail, gammaE, gammaT, gammaPi⟩
  have readF : Γ ⊢[PRAAx] evaluate P.1 u ≐ evaluate P.1 point := evaluate_congr (.eqRefl P.1) query
  have readM : Γ ⊢[PRAAx] evaluate P.2 u ≐ evaluate P.2 point := evaluate_congr (.eqRefl P.2) query
  have norm := bound_congr readM.eqSymm (.eqRefl C) (.eqRefl one) cap
  have original := stored_right_product d t z Y D E T k C B hd odd ht hD hB hE hT head tail gammaE gammaT gammaPi norm
  ipra_rcases original as ⟨close, floor⟩
  ipra_split
  · exact distance_congr (qmul_congr readF readM) (.eqRefl _) (.eqRefl _) (.eqRefl _) close
  · exact floor

#print axioms right_product_at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryUniformRight
