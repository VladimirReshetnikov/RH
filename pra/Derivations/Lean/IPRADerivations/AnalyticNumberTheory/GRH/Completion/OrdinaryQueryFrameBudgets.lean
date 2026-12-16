import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUpperClock

/-! # Obtain both open-cell comparisons from the ordinary dimension data

Keep the same marked geometry, class counts and coordinate programs.
The clock inequalities follow from the supply guard. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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
open SpreadNeighborQuarter (bounds_at_coordinate Charts)

theorem frame_budgets_of_supply (r : Request) (t : PTm 1) (c : Charts)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (R d L B C : PTm 1) :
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
    let m := dimensionStep s j c R d L B C
    [r.supplyGuard t] ⊢[PRAAx] m.geometry ⟶ m.counts ⟶
      Frame.budgets R d L b q p (fieldPrime s j) k f ρ w u (halfGap x) P Q B C := by
  intro s x j f b w u M width q p ρ k P Q m
  have sync := clocks_of_supply r t hN
  have hp := sync.andE₂.andE₂.andE₁
  have hq := sync.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  ipra_enter [geom,card] with [sync,hp,hq]
  have step := bounds_at_coordinate
    (Γ := m.counts :: m.geometry :: [r.supplyGuard t]) c R d L b q p (fieldPrime s j)
    k ρ w u (halfGap x) P Q B C x (fieldDiscriminant s) (rootScale s) (massPower s)
  have places : fullCount (num 18480) x = f :=
    congrArg (fun a => fullCount a x) (query_modulus r).symm
  dsimp only at step
  rw [places] at step
  exact (step sync.andE₁ sync.andE₂.andE₁ sync.andE₂.andE₂ geom card).2 hp hq (source_le_gap x)

#print axioms frame_budgets_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
