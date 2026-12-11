import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredResidualRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripBoundaryInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedRightPhaseBudget

/-! The right-boundary implication for the actual indexed retained
primitive strip residual. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStripRightInput

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (count)
open RectangularGridIndex (column coordinate_bounds index last row)
open TwistChoiceSelection (parameters)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRetainedCompactSchedule (detectorBits)
open TwistThetaRetainedRightPhaseBudget (phase_paid)
open TwistThetaRetainedStoredResidual (storedResidual)
open TwistThetaRetainedStoredResidualRight (right_boundary_of_unmarked)
open TwistThetaStripBoundaryInputs (gridPoint)
open TwistThetaStripGrid (denominator height origin width)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem right_input_of_unmarked (d Q o a g W s p₀ z h b i : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (Q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (Q*W) g))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight (Q*W) g h) b)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision Q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters Q a (selectorData Q g W s p₀ z)) ≐ zero)
    (precision : Γ ⊢[PRAAx] le (detectorBits (pw (Q*W) g)) s) :
    let Y := stripHeight (Q*W) g h
    let t := pw (Q*W) g
    let P := storedResidual d Q o s t z Y ((Q*W)*(Q*W)+num 3)
    Γ ⊢[PRAAx] (column (width b) i ≐ width b) ⟶ bounded (evaluate P (gridPoint Y b i)) (num 26) t := by
  intro Y t P
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have phasePaid := phase_paid t s ht precision
  ipra_enter [right] with [hQ,ho,hd,odd,hW,size,large,hb,hi,clock₀,off,phasePaid]
  let Δ := (column (width b) i ≐ width b) :: Γ
  let y := row (width b) i
  have hy := (coordinate_bounds (width b) (height Y b) i hi).andE₂
  have address : Δ ⊢[PRAAx] i ≐ index (width b) (width b) y :=
    (div_mod i (width b)).andE₁.eqTrans (congrAdd (.eqRefl _) right)
  have query : Δ ⊢[PRAAx]
      GaussianSquareGrid.node (origin Y) (denominator b) (width b) (index (width b) (width b) y) ≐ gridPoint Y b i := by
    change Δ ⊢[PRAAx] GaussianSquareGrid.node (origin Y) (denominator b) (width b) (index (width b) (width b) y) ≐
      GaussianSquareGrid.node (origin Y) (denominator b) (width b) i
    ipra_congr (GaussianSquareGrid.node (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl (origin Y), .eqRefl (denominator b), .eqRefl (width b), address.eqSymm]
  have estimate := right_boundary_of_unmarked d Q o a g W s p₀ z Y b y
    hQ ho hd odd hW size large hb hy clock₀ off phasePaid
  exact bound_congr (evaluate_congr (.eqRefl P) query) (.eqRefl _) (.eqRefl _) estimate.andE₁

#print axioms right_input_of_unmarked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStripRightInput
