import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeedCoverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRegular

/-! # The two ordinary coefficient tests from retained rank fractions

The scale is read off the query. A retained orbit at each prime
supplies the coefficient tests by the constant diagonal formula. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular (coversOrbit)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadRamifiedIndex (RegularWitness)
open TerminalJoinNearBound (base)

variable (r : Request)

def seedScale := two * pw (base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)) (num 8)

/-- One family of retained columns for each of the two prime levels. -/
structure SeedPair where
  W : PTm 1
  j : PTm 1
  Y : PTm 1
  k : PTm 1

variable (w : RegularWitness) (v : SeedPair)

def withSeeds : RegularWitness :=
  let a := w.projection
  let e := querySpan r a.span
  { w with projection := { a with
      first := a.first.fromSeeds v.W v.j e.N e.args
      second := a.second.fromSeeds v.Y v.k e.N e.args } }

def seedRanks :=
  let e := querySpan r w.projection.span
  coversOrbit (seedScale r) e.q e.p e.d e.f v.W v.j ⋏
    coversOrbit (seedScale r) e.q e.p e.d e.f v.Y v.k

theorem coefficients_of_ranks
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] seedRanks r w v) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (onGroup r (withSeeds r w v)).projection.coefficients
      r.movingInputs (movingOrder r.tailOrder) := by
  let a := w.projection
  let s := r.movingInputs
  have fields := (link_with_fields r r.tailOrder (piStep s) (rootScale s) hN
    (le_add_right _ _) (Common.one_le_succ _)).andE₁
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  exact .andI (a.first.coefficients_of_coverage hq hp h.andE₁)
    (a.second.coefficients_of_coverage hq hp h.andE₂)

#print axioms coefficients_of_ranks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
