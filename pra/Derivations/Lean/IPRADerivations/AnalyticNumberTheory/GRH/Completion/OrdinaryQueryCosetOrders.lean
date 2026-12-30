import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMeasuredLattice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScanMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalContentMultiplier

/-! # A computed multiplier for the ordinary coset basis

The rank and the dimension are those of the greedy construction.
Below the comparison limit take the required order minus twice
the normalized lattice order per copy. The determinant and this
multiplier together meet the tests at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalMeasuredLattice (multiplier meets_target)
open RationalPrimeValuation (nonzero)

variable {Γ : List (Fm PTm 1)} (u : GaussianWitness) (q : Request) (e : PTm 1)

def GaussianWitness.measuredDimension := (u.cosetProjection q).orbit.frame.trace.columns

def GaussianWitness.measuredMesh := (u.cosetProjection q).orbit.M

def GaussianWitness.cosetMultiplier :=
  let r := u.measuredRank q
  let f := sampleOrders q r (u.measuredDimension q) e (u.measuredMesh q)
  multiplier f (u.measuredColumns q) (u.measuredRows q) r ((u.cosetSource q).clearing q) e
    (comparisonLimit q (u.measuredPower q e))

theorem GaussianWitness.multiplier_nonzero :
    Γ ⊢[PRAAx] nonzero (u.cosetMultiplier q e) :=
  RationalMeasuredLattice.multiplier_nonzero _ _ _ _ _ _ _

theorem GaussianWitness.coset_split {p : PTm 1}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] localSplit q (u.measuredRank q) (u.measuredDimension q) e (u.measuredMesh q)
      p (u.measuredPower q e) (u.cosetMultiplier q e) := by
  let r := u.measuredRank q
  let v := u.measuredDimension q
  let M := u.measuredMesh q
  let N := comparisonLimit q (u.measuredPower q e)
  have rank := (Prf.impI (u.measured_rank q hN)).ofNil.impE guard
  refine meets_target (sampleOrders q r v e M) (u.measuredColumns q) (u.measuredRows q) r
    ((u.cosetSource q).clearing q) e N hp rank ((u.cosetSource q).clearing_nonzero q)
    (Common.succ_le_succ (le_add_left _ _)) ?_
  exact .impI (requiredOrder_nonpositive q r v e M N hp.wk
    (le_trans (le_add_right _ _) (le_succ_self _)) Prf.hyp0)

#print axioms GaussianWitness.multiplier_nonzero
#print axioms GaussianWitness.coset_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
