import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftRanks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicGramPower
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredContent

/-! # The actual measured columns of the ordinary query

Read the greedy selection in the Euclidean coordinates of the coset
representation. Remove the clearing on each column before taking
the power. The determinant is positive and the bound uses just
the cyclic differences, independently of the clearing. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 46900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalCyclicAction (cleared_power_bound)
open RationalFullRankSolver (fullColumns)
open RationalGaussianEmbedding (embed)
open RationalMeasuredLattice (normalized)
open RationalPrimeValuation (nonzero nonzero_power)
open RationalScalarPowerGaussianEmbedding (power)

variable (u : GaussianWitness) (q : Request) (e : PTm 1)

def GaussianWitness.measuredColumns :=
  let s := q.movingInputs
  (u.cosetProjection q).orbit.selectedW s (movingOrder q.tailOrder) (fieldDiscriminant s)

def GaussianWitness.measuredRank :=
  let s := q.movingInputs
  (u.cosetProjection q).orbit.selectedRank s (movingOrder q.tailOrder) (fieldDiscriminant s)

def GaussianWitness.measuredRows := (u.cosetProjection q).orbit.maps.rows

def GaussianWitness.measuredPower :=
  power (normalized (u.measuredColumns q) (u.measuredRows q) (u.measuredRank q)
    ((u.cosetSource q).clearing q)) e

theorem GaussianWitness.measured_rank (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] fullColumns (u.measuredColumns q)
      (u.measuredRows q) (u.measuredRank q) :=
  (u.cosetProjection q).measured_full _ _ _ (u.coset_orbit_data q hN)

theorem GaussianWitness.measured_power (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let f := (TerminalGainCofinalSource.data q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) zero zero).placeCount
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] nonzero (u.measuredPower q e) ⋏
      bounded (embed (u.measuredPower q e)) (pw (pw (two+two) f) (e*u.measuredRank q)) one := by
  intro f
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let a := u.cosetProjection q
  have orbit := u.coset_orbit_data q hN
  have pos := a.measured_positive s t I orbit
  have cap := a.measured_bound s t I orbit (u.coset_input_cap q hN)
  have clear := (u.cosetSource q).clearing_nonzero (Γ := [q.supplyGuard q.tailOrder]) q
  have proof := RationalMeasuredLattice.normalized_order PhiLower.prime_two (u.measured_rank q hN) clear
  exact .andI (nonzero_power e proof.andE₁) (cleared_power_bound e clear pos cap)

#print axioms GaussianWitness.measured_rank
#print axioms GaussianWitness.measured_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
