import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentParameters
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOpenClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGauge

/-! # Shared parameters for the ordinary mixed and diagonal tables

The two masks have the same auxiliary prime, scale, arithmetic level,
order, and number of places. The multiplicity counts labels times classes. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff windowWidth)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelModulus (progressionModulus)
open SpreadBesselScale (sourceRank halfGap)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)
open SpreadLinkFactors (numerator denominator)

open LeanProofs.IPRA.Analysis
open PairedDiscriminants (MomentParameters)
open PrimeRemainderAdmissibleConductor (conductor)
open FinalLevelPiBracket (piNum piDen)
open private pi_num_bounds from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelPiBracket

def momentParameters (r : Request) (t R m L B C mult : PTm 1) : MomentParameters 1 :=
  let s := r.movingInputs
  let x := cutoffCoordinate
  let j := movingOrder t
  let f := fullCount s.leftModulus x
  let b := cofinalBase s x j
  let w := offWeight x (farCutoff s x j) b
  let u := length (fixedPlaces s x j)
  let M := progressionModulus s.leftModulus s.twist x
  let width := windowWidth s x j
  let q := first s.twist M b width
  let p := second s.twist M b width
  let ρ := rank (nearRank x)
  let k := sourceRank x
  let P := numerator (fieldDiscriminant s) f (rootScale s) (piStep s)
  let Q := denominator (rootScale s) (piStep s)
  let N := fieldPrime s j
  let z := piNum (piStep s)
  let v := piDen (piStep s)
  ⟨b,q,p,N,k,f,ρ,w,u,halfGap x,P,Q,B,C,m,R,L,mult,z,v,conductor s.leftModulus x*s.twist⟩

theorem moment_clocks_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) (R m L B C mult : PTm 1) :
    [r.supplyGuard t] ⊢[PRAAx] (momentParameters r t R m L B C mult).clocks := by
  let s := r.movingInputs
  let x := cutoffCoordinate
  let j := movingOrder t
  let v := piDen (piStep s)
  have even := SpreadPairCofinal.even_rank
    (le_trans (by ipra_le!) (SpreadPairCofinal.floor_square s x j (r.supply_large t)))
  have gauge := gauge_parameters_of_supply r t hN
  have capacity := SpreadPairCofinal.capacity s x j (r.supply_large t)
  have sync := clocks_of_supply r t hN
  have clock := open_clock_of_supply r t hN
  have hv : [r.supplyGuard t] ⊢[PRAAx] le one v :=
    Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Primes.fact_pos _)
  have pi := pi_num_bounds (Γ := [r.supplyGuard t]) (piStep s)
  have hz := le_trans (Common.one_le_mul _ _ Common.one_le_two hv) pi.andE₁
  exact .andI sync.andE₁ (.andI gauge (.andI capacity (.andI even
    (.andI hv (.andI hz (.andI pi.andE₂ (.andI sync.andE₂.andE₂.andE₁ clock)))))))

#print axioms moment_clocks_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
