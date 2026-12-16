import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUpperClock
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameBound

/-! # Bound the explicit mixed moment at the ordinary query

The only additional numerical input is the number of coordinates.
The frame product uses the selected lower cut and the actual gap. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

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
open SpreadLinkRatio (lifts)
open SpreadLinkFilling (bessel)

theorem frame_bound_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (B d C : PTm 1) :
    let s := r.movingInputs
    let x := cutoffCoordinate
    let j := movingOrder t
    let f := fullCount s.leftModulus x
    let b := cofinalBase s x j
    let w := offWeight x (farCutoff s x j) b
    let u := length (fixedPlaces s x j)
    let m := progressionModulus s.leftModulus s.twist x
    let width := windowWidth s x j
    let q := first s.twist m b width
    let p := second s.twist m b width
    let ρ := rank (nearRank x)
    let k := sourceRank x
    let P := numerator (fieldDiscriminant s) f (rootScale s) (piStep s)
    let Q := denominator (rootScale s) (piStep s)
    let v := Frame.divisor P Q b w (halfGap x) u k f ρ
    let A := Frame.amount B d C (fieldPrime s j) P Q b k f ρ
    [r.supplyGuard t] ⊢[PRAAx] le C (pw (k+x*b) (k*f)) ⟶
      le one v ⋏ le (pw (pw b (num 5)) (k*f)*A)
        (pw (q*p) (k*f)*(v*(bessel q p k f ρ B*d))) := by
  intro s x j f b w u m width q p ρ k P Q v A
  have cap := upper_level_of_supply r t hN
  have price := coordinate_price_of_supply r t C (Frame.loss k f ρ + lifts ρ * f)
  have sync := clocks_of_supply r t hN
  have tests := sync.andE₁
  have hp := sync.andE₂.andE₂.andE₁
  have hq := sync.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have gap := source_le_gap (Γ := [r.supplyGuard t]) x
  ipra_enter [coord] with [cap,price,tests,gap,hp,hq]
  exact Frame.bound B d C tests hp hq gap cap (price.impE coord)

#print axioms frame_bound_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
