import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredGammaRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryUniformRightCap

/-! The actual ordinary stored strip residual has right-edge norm at
most 26 divided by the original detector cutoff at every ordinate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredResidualRight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength)
open RectangularGridIndex (index)
open TwistChoiceCount (gammaExponent)
open TwistChoiceSelection (parameters)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryRightGammaChart (phaseShift)
open TwistThetaOrdinaryRightGammaFactor (factorObservation)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaOrdinaryRightVertex (right_at_row)
open TwistThetaOrdinaryStoredGammaRight (stored_gamma_on_window)
open TwistThetaOrdinaryStoredResidual (storedGamma storedResidual gamma_length)
open TwistThetaOrdinaryStripResidual (right_norm)
open TwistThetaOrdinaryUniformRight (lowerTime upperTime storedPolynomials stored_lengths right_window_payments)
open TwistThetaOrdinaryUniformRightCap (right_product_of_unmarked)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRightGammaUniformWindow (frozenClockCap)
open TwistThetaStripGrid (denominator denominator_positive height imaginaryNumerator origin width)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 1000000 in
/-- The stored residual has the right norm required by the finite strip
argument under the original unmarked-detector hypotheses. -/
theorem right_boundary_of_unmarked (d q a g W s p₀ z Y b y : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (hb : Γ ⊢[PRAAx] le one b) (hy : Γ ⊢[PRAAx] le y (height Y b))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let t := pw (q*W) g
    let C := (q*W)*(q*W)+num 3
    let D := denominator b
    let B := imaginaryNumerator Y b y
    let point := GaussianSquareGrid.node (origin Y) D (width b) (index (width b) (width b) y)
    let G := factorObservation (binaryLength (accuracyDenominator t)) Y D one B
    Γ ⊢[PRAAx] bounded (evaluate (storedResidual d t z Y C) point) (num 26) t ⋏
      lower G one (pw two (gammaExponent (factorHeight Y))) := by
  intro t C D B point G
  let E := lowerTime t Y
  let T := upperTime t Y
  let k := frozenClockCap (binaryLength (accuracyDenominator t)) Y E T z
  let u := centered (shifted (phaseShift D B) D) D
  let Gp := storedGamma t z Y C
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have hD := denominator_positive b hb
  ipra_rcases (right_at_row Y b y hb hy) as ⟨hB, query⟩
  ipra_rcases (right_window_payments t z Y D B hD hB) as ⟨hE, hT, head, tail, gammaE, gammaT, gammaPi⟩
  have source := stored_gamma_on_window t z Y D E T k C B ht hD hB hE hT head tail gammaE gammaT gammaPi
  ipra_rcases source as ⟨near, hStored, hOriginal⟩
  have read : Γ ⊢[PRAAx] evaluate Gp u ≐ evaluate Gp point := evaluate_congr (.eqRefl Gp) query
  have reverse : Γ ⊢[PRAAx] distanceBounded (evaluate Gp point) G one (num 8*t) :=
    distance_congr read (.eqRefl G) (.eqRefl one) (.eqRefl _) near
  have h8 : Γ ⊢[PRAAx] le one (num 8*t) := by ipra_pos with [ht]
  have storedBound : Γ ⊢[PRAAx] bounded (evaluate Gp point) (num 4) one :=
    bound_congr read (.eqRefl _) (.eqRefl _) hStored
  ipra_rcases (right_product_of_unmarked d q a g W s p₀ z Y b y hd odd hq hW size large hb hy clock₀ off)
    as ⟨productNear, floor⟩
  ipra_rcases (stored_lengths (Γ := Γ) d t z Y C) as ⟨hF, hM⟩
  ipra_split
  · exact right_norm _ _ Gp _ _ _ point G (num 3) (num 4) one (num 8*t) t
      hF hM (gamma_length t z Y C) h8 ht hOriginal storedBound
      (distance_symmetric _ _ _ _ h8 reverse) (by ipra_le!) productNear
  · exact floor

#print axioms right_boundary_of_unmarked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredResidualRight
