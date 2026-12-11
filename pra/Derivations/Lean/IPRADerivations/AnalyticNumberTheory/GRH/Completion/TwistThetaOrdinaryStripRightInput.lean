import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredResidualRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripBoundaryInputs
import IPRADerivations.Core.BinderTactics

/-! The right-edge input of the ordinary finite rectangle maximum uses
the literal row-major index and the same stored residual. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStripRightInput

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open RectangularGridIndex (column coordinate_bounds index last row)
open TwistChoiceSelection (parameters)
open TwistThetaOrdinaryStoredResidual (storedResidual)
open TwistThetaOrdinaryStoredResidualRight (right_boundary_of_unmarked)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaStripBoundaryInputs (gridPoint)
open TwistThetaStripGrid (denominator height origin width)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The right conjunct of the original boundary input at an arbitrary
in-range encoded vertex. -/
theorem right_input_of_unmarked (d q a k W s p₀ z h b i : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) k))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight (q*W) k h) b)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q k W s p₀ z)) ≐ zero) :
    let Y := stripHeight (q*W) k h
    let t := pw (q*W) k
    let P := storedResidual d t z Y ((q*W)*(q*W)+num 3)
    Γ ⊢[PRAAx] (column (width b) i ≐ width b) ⟶ bounded (evaluate P (gridPoint Y b i)) (num 26) t := by
  intro Y t P
  ipra_enter [right] with [hd, odd, hq, hW, size, large, hb, hi, clock₀, off]
  let Δ := (column (width b) i ≐ width b) :: Γ
  let y := row (width b) i
  have hy := (coordinate_bounds (width b) (height Y b) i hi).andE₂
  have address : Δ ⊢[PRAAx] i ≐ index (width b) (width b) y :=
    (div_mod i (width b)).andE₁.eqTrans (congrAdd (.eqRefl _) right)
  have query : Δ ⊢[PRAAx]
      GaussianSquareGrid.node (origin Y) (denominator b) (width b) (index (width b) (width b) y) ≐
      gridPoint Y b i := by
    change Δ ⊢[PRAAx] GaussianSquareGrid.node (origin Y) (denominator b) (width b) (index (width b) (width b) y) ≐
      GaussianSquareGrid.node (origin Y) (denominator b) (width b) i
    ipra_congr (GaussianSquareGrid.node (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl (origin Y), .eqRefl (denominator b), .eqRefl (width b), address.eqSymm]
  have estimate := right_boundary_of_unmarked d q a k W s p₀ z Y b y
    hd odd hq hW size large hb hy clock₀ off
  exact bound_congr (evaluate_congr (.eqRefl P) query) (.eqRefl _) (.eqRefl _) estimate.andE₁

#print axioms right_input_of_unmarked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStripRightInput
