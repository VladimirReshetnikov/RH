import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGridPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGridTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPhaseGrid

/-! # The phase-ordered table supplies all ordinary basis tests -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadSplit.Bessel (phase_grid)
open SpreadSplit.Bessel.Rows (Labels)

variable (u : GaussianWitness) (r : Request)

def phaseArgs :=
  let e := querySpan r u.data.projection.span
  Labels.args e.q e.p (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate) e.f

def phaseTable := u.gridTable r Labels.order (u.phaseArgs r)

theorem phase_table_tests (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorTests r (u.phaseTable r) (u.gridDivisor r) := by
  have fields := bessel_fields r u.data false hN
  have h := phase_grid fields.andE₁ fields.andE₂.andE₁ (width_of_supply r r.tailOrder)
    (middle_positive r r.tailOrder) (query_place_positive r hN)
  exact u.grid_table_tests r (P := Labels.order) (Q := Labels.inverse) (z := u.phaseArgs r) hN h

def phaseRemainder := u.denominatorRemainder r (u.phaseTable r) (u.gridDivisor r)

theorem phase_orbit (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.phaseRemainder r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (u.gridOrbit r (u.phaseTable r)) :=
  u.check_grid_orbit r _ hN (u.phase_table_tests r hN) h

#print axioms phase_table_tests
#print axioms phase_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
