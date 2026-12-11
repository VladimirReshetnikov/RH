import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredGammaRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedRightProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredResidual

/-! The actual retained stored strip residual has the right-edge norm
bound at every indexed ordinate of the original strip. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredResidualRight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (count)
open RectangularGridIndex (index)
open TwistChoiceCount (gammaExponent)
open TwistChoiceSelection (parameters)
open TwistThetaCoefficientPhaseTransfer (rowError)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryRightGammaChart (phaseShift)
open TwistThetaOrdinaryRightGammaFactor (factorObservation)
open TwistThetaOrdinaryRightVertex (right_at_row)
open TwistThetaOrdinaryStoredGammaRight (stored_gamma_on_window_for_parity)
open TwistThetaOrdinaryStripResidual (right_norm)
open TwistThetaOrdinaryUniformRight (uniformSchedule right_window_payments_for_parity)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRetainedPrimitiveData (thetaParity theta_parity_le_one)
open TwistThetaRetainedRightProduct (right_product_of_unmarked)
open TwistThetaRetainedStoredResidual (storedGamma storedResidual stored_lengths gamma_length)
open TwistThetaStripGrid (denominator denominator_positive height imaginaryNumerator origin width)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem right_boundary_of_unmarked (d Q o a g W s p₀ z Y b y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (Q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (Q*W) g))
    (hb : Γ ⊢[PRAAx] le one b) (hy : Γ ⊢[PRAAx] le y (height Y b))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision Q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters Q a (selectorData Q g W s p₀ z)) ≐ zero)
    (phasePaid : Γ ⊢[PRAAx] le (num 32*rowError*pw (Q*W) g) (GaussianCoefficientNameBounds.unit s)) :
    let t := pw (Q*W) g
    let C := (Q*W)*(Q*W)+num 3
    let J := uniformSchedule t z Y C
    let D := denominator b
    let B := imaginaryNumerator Y b y
    let j := thetaParity Q o
    let point := GaussianSquareGrid.node (origin Y) D (width b) (index (width b) (width b) y)
    let G := factorObservation J.gammaPrecision Y D j B
    Γ ⊢[PRAAx] bounded (evaluate (storedResidual d Q o s t z Y C) point) (num 26) t ⋏
      lower G one (pw two (gammaExponent (factorHeight Y))) := by
  intro t C J D B j point G
  let E := J.lowerTimeDenominator
  let T := J.upperTime
  let k := J.frozenPiClock
  let u := centered (shifted (phaseShift D B) D) D
  let Gp := storedGamma j t z Y C
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have hD := denominator_positive b hb
  have hj := theta_parity_le_one (Γ := Γ) Q o
  ipra_rcases right_at_row Y b y hb hy as ⟨hB,query⟩
  ipra_rcases right_window_payments_for_parity t z Y D j B hD hB hj as
    ⟨hE,hT,head,tail,gammaE,gammaT,gammaPi⟩
  have source := (stored_gamma_on_window_for_parity t z Y D E T k C j B ht hD hB hE hT head tail hj)
    gammaE gammaT gammaPi
  ipra_rcases source as ⟨near,hStored,hOriginal⟩
  have read : Γ ⊢[PRAAx] evaluate Gp u ≐ evaluate Gp point := evaluate_congr (.eqRefl Gp) query
  have close : Γ ⊢[PRAAx] distanceBounded (evaluate Gp point) G one (num 8*t) :=
    distance_congr read (.eqRefl G) (.eqRefl one) (.eqRefl _) near
  have storedBound : Γ ⊢[PRAAx] bounded (evaluate Gp point) (num 4) one :=
    bound_congr read (.eqRefl _) (.eqRefl _) hStored
  have h8 : Γ ⊢[PRAAx] le one (num 8*t) := by ipra_pos with [ht]
  ipra_rcases right_product_of_unmarked d Q o a g W s p₀ z Y b y
    hQ ho hd odd hW size large hb hy clock₀ off phasePaid as ⟨product,floor⟩
  ipra_rcases stored_lengths (Γ := Γ) d Q o s t z Y C as ⟨hF,hM⟩
  exact .andI
    (right_norm _ _ Gp _ _ _ point G (num 3) (num 4) one (num 8*t) t
      hF hM (gamma_length j t z Y C) h8 ht hOriginal storedBound
      (distance_symmetric _ _ _ _ h8 close) (by ipra_le!) product) floor

#print axioms right_boundary_of_unmarked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredResidualRight
