import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUpperClock
import IPRADerivations.Combinatorics.WeightedTests.SpreadReverseTotals

/-! # The upper moment ratio at the ordinary query

The coordinate count, reverse dimension counts and reverse volume
comparison are the remaining inputs. The Bessel column bound uses
the actual half gap. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
  (reverseCounts reverseVolume reverse_room ratio_of_totals)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank admissible_rank_bounds)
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
open SpreadBesselFactorials (series)

theorem upper_ratio_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (G d L B C X J W a : PTm 1) :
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
    let Y := SpreadNeighborRankWeights.Program.numerator b w (halfGap x) u k f ρ J
    [r.supplyGuard t] ⊢[PRAAx] le C (pw (k+x*b) (k*f)) ⟶ le (two*a) (k*f) ⟶
      reverseVolume P Q k f ρ X J (series k (pred (lifts ρ))) b a ⟶
      reverseCounts G d L k (fieldPrime s j) f ρ B C X Y W ⟶
      le (pw (pw b (num 5)) (k*f)*(G*(d*d))) (pw (q*p) (k*f)*(L*(bessel q p k f ρ B*d))) := by
  intro s x j f b w u m width q p ρ k P Q Y
  have cap := upper_level_of_supply r t hN
  have price := coordinate_price_of_supply r t C (a + lifts ρ * f)
  have tests := (clocks_of_supply r t hN).andE₁
  have pos : [r.supplyGuard t] ⊢[PRAAx] le one (nearRank x) := pw_one_le Common.one_le_two _
  have small : [r.supplyGuard t] ⊢[PRAAx] le k (auxiliaryRank x) :=
    Order.monus_le_of_le_add (by ipra_le! with [pos])
  have gap := le_trans small (le_base_pw (Common.one_le_succ (num 7)))
  ipra_enter [coord,room,vol,card] with [cap,price,tests,gap]
  have cost := (price.impE coord).impE (reverse_room tests.andE₁.andE₂.andE₂.andE₁ room)
  exact ratio_of_totals tests gap cap cost vol card

#print axioms upper_ratio_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
