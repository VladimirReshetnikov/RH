import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeScheduledPrices

/-! # The weighted scalar comparison at explicit mesh and horizon

The argument to the shared clock is one plus the full charge for
the corrected table. In particular equal signs in a size reserve
still increase the mesh though they cancel in the signed sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open SignedPrimeHeight (Scale atIndex balancedBudget realAt row)
open TerminalCorrectedPrice (corrected)
open TerminalGainArchCofinal (level)
open TerminalGainArchSharedClock (meshAt horizonAt)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (size)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)

variable (I : PriceInputs) (d : NormModels) (s : Inputs) (t B D r : PTm 1)
  (z : Chart) (v q₁ q₂ O J : PTm 1)

def clockInput (y : Chart) (o : SourceData) (r K : PTm 1) :=
  let C := corrected o y.combined r y.clearing
  succ ((num 10+num 4*size C (y.extent o) (var 0))*K)

def atClock (M L : PTm 1) (check : Scale → ZB → PTm 1 → ZT 1 → Fm PTm 1) :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let K := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact o.far*E*fact L
  let S := scale o z K E M L
  let A := FlatRows.dyadicRows s x q₁ q₂ S (length o.places) o.base (offWeight x o.far o.base)
    (fact o.far) M L (periodAt s x t D M L) E
  let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
  let f := planeColumns A s t B D z q₁ q₂ O J
  check S.index f (atIndex v)
    (ZT.ofNat (atIndex v*(num 3*arch (atIndex T) (atIndex o.placeCount)
      (atIndex o.lifts) (atIndex o.base)+atIndex (auxiliaryRank x)*atIndex β)))

def clockBudget (M L : PTm 1) :=
  atClock s t B D z v q₁ q₂ O J M L fun S => balancedBudget S (realAt I.cost) (row I.rows one)

theorem scheduled_at_clock :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let R := I.envelope s t B D q₁ q₂
    let y := reserveChart z (d.extra s t B o z v R)
    let A := clockInput y o r (denominator s x t B)
    let M := meshAt s x t A
    let L := horizonAt s x t D A (y.extent o)
    I.scheduledTest d s t B D r z v q₁ q₂ O J = I.clockBudget s t B D z v q₁ q₂ O J M L := rfl

theorem scheduled_of_clock {Δ : List (Fm PTm 1)} :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let I₁ := I.withScheduled d s t B D r z v q₁ q₂ O J
    let R := I₁.envelope s t B D q₁ q₂
    let y := reserveChart z (d.extra s t B o z v R)
    let A := clockInput y o r (denominator s x t B)
    let M := meshAt s x t A
    let L := horizonAt s x t D A (z.extent o)
    (Δ ⊢[PRAAx] I.clockBudget s t B D z v q₁ q₂ O J M L) →
    (Δ ⊢[PRAAx] I.scheduledTest d s t B D r z v q₁ q₂ O J) := by
  intro x o I₁ R y A M L h
  rw [I.scheduled_at_clock]
  exact h

#print axioms scheduled_of_clock
#print axioms scheduled_at_clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
