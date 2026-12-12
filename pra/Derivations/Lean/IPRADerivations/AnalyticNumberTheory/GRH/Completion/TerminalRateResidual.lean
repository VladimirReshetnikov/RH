import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCancellation

/-! A sufficient balance test without a near or far scalar remainder.
It uses the unchanged unit column and the signed centre correction.
The mesh and horizon can be chosen after the clearing denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateResidual

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open SpreadGreedyScalar (translates)
open SpreadRamifiedOrbit (count)
open TerminalAmountReserve (error level)
open TerminalGainCofinalSource (data)
open TerminalGainScalarAmounts (amount amounts errorUnit)
open TerminalGainScalarCredit (correction)
open TerminalGainScalarMesh (errorBound)
open TerminalGainScalarMeshBudget (rate)
open TerminalGainScalarSigned (gain)
open TerminalGainWeight (column)
open TerminalJoinNearBound (charge left right loss shortPosHalf shortNegHalf)
open TerminalOrbitCeiling (selected target)
open TerminalOrbitComparison (Columns)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateCancellation (keep cancel restore)
open TerminalRateClearing (coefficient common denominator exact_scale)
open TerminalSignedProducer (difference)
open TerminalSourceMeshPrice (check)

variable {Γ : List (Fm PTm 1)}

def credit (s : Inputs) (x t B P M L : PTm 1) :=
  let z := data s x t B P
  let V := rate z.far
  let H := fact (harmonicHorizon (atNear s x t))
  let J := V*coefficient s x t
  let A := z.rank*allUnits z (column M L) z.far (var 0)
  ZT.ofNat (z.base*(V*H*correction true s x t B P M L)+J*A)-
    ZT.ofNat (z.base*(V*H*correction false s x t B P M L))

def allowance (s : Inputs) (x t B r v τ d : PTm 1) :=
  let z := data s x t B zero
  let E := errorUnit (atNear s x t) (length z.places) (totalPlaceCount x) x z.baseLogNum
  let paid := error s x t B r+r*common s x t*keep E
  difference s x t B r v zero paid zero zero zero τ d

theorem residual (s : Inputs) (x t B P M L r v τ d : PTm 1) (cost : ZT 1)
    (unitRight : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B P
    let V := rate z.far
    let J := V*coefficient s x t
    let D := denominator s x t B
    let vp := shortPosHalf s x t B r zero zero (error s x t B r)
    let vm := shortNegHalf s x t B r zero
    let goal := difference s x t B r v zero vp vm zero zero τ d
    (Γ ⊢[PRAAx] check z r D one J M L cost (allowance s x t B r v τ d) (credit s x t B P M L)) →
    (Γ ⊢[PRAAx] check z r D one (TerminalGainScalarSigned.denominator s x t B P V) M L cost goal (gain s x t B P M L V)) := by
  intro z V J D vp vm goal h
  let cfg := atNear s x t
  let u := length z.places
  let c := totalPlaceCount x
  let H := fact (harmonicHorizon cfg)
  let Z := pw z.baseLogDen (num 4)
  let E := errorUnit cfg u c x z.baseLogNum
  let A := z.rank*allUnits z (column M L) z.far (var 0)
  have read := amounts (Γ := Γ) cfg u c x z.lifts z.baseLogDen z.baseLogNum unitRight
  have cleared := (exact_scale s x t B srcF srcG large hB).andE₂
  have mesh := TerminalGainScalarCofinalBudget.paid s x t B P L unitRight srcF srcG large hB
  have jread : Γ ⊢[PRAAx] TerminalGainScalarSigned.denominator s x t B P V ≐ J :=
    mul_assoc V H _
  dsimp only [gain,check]
  ipra_rw [jread]
  refine restore z r D J M L cost _ _ _ _ h ?_
  exact cancel r D (coefficient s x t) z.far z.base z.lifts Z z.baseLogDen (common s x t) V
    (fact L) H (amount true cfg u c x) (amount false cfg u c x) E (errorBound cfg u c x L)
    (correction true s x t B P M L) (correction false s x t B P M L) A
    (error s x t B r) (level s x t B) v (charge s x t B τ d)
    (left s x t B) (right s x t B) (loss s x t B)
    read.andE₁ read.andE₂.andE₁ read.andE₂.andE₂ cleared mesh

def ceiling (s : Inputs) (t B : PTm 1) (a : Columns) :=
  let d := count a.blocks a.interior a.factors
  let τ := translates s cutoffCoordinate t B a.target d
  allowance s cutoffCoordinate t B (selected s t B a) a.target τ d

theorem at_columns (s : Inputs) (t B P M L : PTm 1) (a : Columns) (cost : ZT 1)
    (unitRight : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate) (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    let z := data s x t B P
    let V := rate z.far
    let J := V*coefficient s x t
    let D := denominator s x t B
    let r := selected s t B a
    (Γ ⊢[PRAAx] check z r D one J M L cost (ceiling s t B a) (credit s x t B P M L)) →
    (Γ ⊢[PRAAx] check z r D one (TerminalGainScalarSigned.denominator s x t B P V) M L cost (target s t B a zero zero zero) (gain s x t B P M L V)) := by
  let d := count a.blocks a.interior a.factors
  exact residual s cutoffCoordinate t B P M L (selected s t B a) a.target
    (translates s cutoffCoordinate t B a.target d) d cost unitRight srcF srcG large hB

#print axioms residual
#print axioms at_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateResidual
