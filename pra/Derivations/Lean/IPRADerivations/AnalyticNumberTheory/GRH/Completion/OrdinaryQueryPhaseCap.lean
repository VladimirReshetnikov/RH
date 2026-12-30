import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGridSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCyclicColumn

/-! # The cyclic source bound for the phase table

Keep the group order and the grid denominator in each column.
Their square fits inside the source allowance before applying
the cyclic differences. The bound transfers to the determinant
of the selected columns without dividing out the clearing. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 59500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra

open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply natCode_order)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalDivision (positive)
open RationalIndependentColumns (columnCap column_cap_mono)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open TerminalRateCyclicSourceCap (cyclicCap)

variable (u : GaussianWitness) (q : Request)

theorem phase_input_cap (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let w := (u.denominatorProjection q (u.phaseTable q) (u.gridDivisor q)).orbit
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] columnCap w.maps.G
      (w.inputPool s t (fieldDiscriminant s)) w.maps.target w.maps.width
      (cyclicCap s cutoffCoordinate t) := by
  intro s t w
  let c := (querySpan q u.data.projection.span).N * u.gridDivisor q
  let z := TerminalGainCofinalSource.data s cutoffCoordinate t zero zero
  let V := pw (two+two) z.placeCount
  have read : [q.supplyGuard q.tailOrder] ⊢[PRAAx]
      u.denominatorCap q (u.gridDivisor q) ≐ natCode (c*c*V) :=
    (multiply_congr (natCode_multiply c c)
      ((natCode_multiply one V).eqTrans (natCode_congr (one_mul V)))).eqTrans
      (natCode_multiply _ _)
  have bound := mul_le_mul_right V (u.grid_square q hN)
  exact column_cap_mono (u.denominator_input_cap q _ _ hN (u.phase_table_tests q hN))
    (rationalLE_congr read.eqSymm (natCode_multiply (cosetAllowance q) V).eqSymm
      (natCode_order _ _ bound))

theorem phase_gram_cap (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant s
    let w := (u.denominatorProjection q (u.phaseTable q) (u.gridDivisor q)).orbit
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] positive (w.measuredGram s t D) ⋏
      rationalLE (w.measuredGram s t D) (scalarPower (cyclicCap s cutoffCoordinate t)
        (w.selectedRank s t D)) := by
  intro s t D w
  let a := u.denominatorProjection q (u.phaseTable q) (u.gridDivisor q)
  have orbit := u.orbit_of_denominator q _ _ hN (u.phase_table_tests q hN)
  exact .andI (a.measured_positive s t D orbit)
    (a.measured_bound s t D orbit (u.phase_input_cap q hN))

#print axioms phase_input_cap
#print axioms phase_gram_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
