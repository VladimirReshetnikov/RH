import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitGraphGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitDivisor

/-! # A positive integer determinant for the phase table

Use the very same selection for the real bound and the graph
divisor. The resulting integer bound includes the grid scale
inside the given source allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 64000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open GaussianRationalSyntheticBounds (natCode_multiply)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalGraphColumns (divisor gram_natural_bounds)
open RationalMatrixAlgebra (wellFormedRect_matMul)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCyclicSourceCap (cyclicCap)

variable (u : GaussianWitness) (q : Request)

theorem phase_divisor_one (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant s
    let w := (u.denominatorProjection q (u.phaseTable q) (u.gridDivisor q)).orbit
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] divisor (w.selectedW s t D) w.maps.rows
      (w.selectedRank s t D) ≐ one := by
  intro s t D w
  exact w.selected_divisor_one s t D rfl rfl (q.supply_sources q.tailOrder).andE₁.andE₁
    (u.orbit_of_denominator q _ _ hN (u.phase_table_tests q hN))

theorem phase_gram_integer (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant s
    let w := (u.denominatorProjection q (u.phaseTable q) (u.gridDivisor q)).orbit
    let f := (TerminalGainCofinalSource.data s cutoffCoordinate t zero zero).placeCount
    let g := w.measuredGram s t D
    let a := zabs (numeratorOf g)
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] (denominatorOf g ≐ one) ⋏ le one a ⋏
      le a (pw (cosetAllowance q * pw (two+two) f) (w.selectedRank s t D)) := by
  intro s t D w f g a
  exact gram_natural_bounds (C := cyclicCap s cutoffCoordinate t)
    (wellFormedRect_matMul _ _ _ _ _) (u.phase_divisor_one q hN)
    (natCode_multiply (cosetAllowance q) (pw (two+two) f)) (u.phase_gram_cap q hN)

#print axioms phase_divisor_one
#print axioms phase_gram_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
