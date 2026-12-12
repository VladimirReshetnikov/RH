import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedOrbitData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSignedProducer

/-! A single family of orbit columns for the terminal comparison.
The size of the selected tuple, its rank and both short volume
halves use the same source dimensions and the same lookup tables.
The finite moment and rational height comparisons remain premises. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalPrimeValuation (nonzero)
open ScalarElevenCofinal (scalarAtCutoff11)
open SpreadGreedyScalar (rank translates)
open SpreadRamifiedOrbit (count requirements observations)
open TerminalAmountReserve (error)
open TerminalJoinNearBound (shortPosHalf shortNegHalf)
open TerminalSignedHeight (support archimedean reading)
open TerminalSignedProducer (difference)

structure Columns where
  preimage : PTm 2
  spanRank : PTm 2
  projected : PTm 2
  target : PTm 1
  blocks : PTm 1
  interior : PTm 1
  factors : PTm 1
  scale : PTm 1
  moment : PTm 1
  datum : PTm 1

structure Height where
  rational : PTm 1
  caps : PTm 1
  extra : PTm 1
  power : PTm 1
  degree : PTm 1
  upperNum : PTm 1
  upperDen : PTm 1
  denominator : PTm 1
  precision : PTm 1

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t M : PTm 1) (a : Columns) (b : Height)

def checks (H gp gm : PTm 1) :=
  let n := cutoffCoordinate
  let s := count a.blocks a.interior a.factors
  let r := rank S n t M a.preimage a.spanRank a.target s a.datum
  let τ := translates S n t M a.target s
  let vp := shortPosHalf S n t M r H gp (error S n t M r)
  let vm := shortNegHalf S n t M r gm
  let C := support b.rational b.power b.extra
  le one M ⋏
    requirements S n t M a.preimage a.spanRank a.projected a.target a.blocks a.interior
      a.factors a.scale a.moment a.datum ⋏
    le one b.degree ⋏ le one b.power ⋏ le one b.upperDen ⋏ le one b.denominator ⋏
    nonzero b.rational ⋏ signedBounds b.caps C b.rational b.power b.degree ⋏
    archimedean b.rational b.power b.upperNum b.upperDen ⋏
    reading b.caps C b.power b.degree b.upperNum b.upperDen b.denominator b.precision
      (difference S n t M r a.target H vp vm gp gm τ s)

theorem scalar (H gp gm : PTm 1)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (input : Γ ⊢[PRAAx] checks S t M a b H gp gm) :
    Γ ⊢[PRAAx] le one M ⋏ scalarAtCutoff11 S t M := by
  unfold checks at input
  ipra_rcases input as ⟨hM,orbits,degree,power,den,scale,nz,places,cap,read⟩
  let d := count a.blocks (succ a.interior) a.factors
  let s := count a.blocks a.interior a.factors
  have obs := observations S cutoffCoordinate t M a.preimage a.spanRank a.projected
    a.target a.blocks a.interior a.factors a.scale a.moment a.datum
    sources.andE₁ sources.andE₂ large orbits
  exact .andI hM (TerminalSignedProducer.scalar_short S t M a.preimage a.spanRank a.projected
    a.target d s a.factors (succ a.interior) a.scale a.moment a.datum H gp gm
    b.rational b.caps b.extra b.power b.degree b.upperNum b.upperDen b.denominator b.precision
    sources.andE₁ sources.andE₂ large hM obs degree power den scale nz places cap read)

#print axioms scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitComparison
