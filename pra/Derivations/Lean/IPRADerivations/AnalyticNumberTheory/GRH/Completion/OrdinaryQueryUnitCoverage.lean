import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySignedModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassUpper

/-! # Paying for the class comparison at the level prime

The exceptional term alone pays for the additive error in the
class estimate. This leaves the ordinary loss untouched and gives
a further sixty units per place in the signed comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SignedNetBudget (unit_net_of_class_upper)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open TerminalAmountReserve (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainWeight (column)
open TerminalJoinNearBound (loss)
open TerminalOriginalGainTranspose (classOne)
open TerminalRateClassChange (class_upper)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)} (q : Request) (B : PTm 1)

def unitObservation :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  let a := x*(principalData q q.tailOrder B).base
  let w := unitPrice q B
  TerminalRateClassTransfer.test s x t B w.mesh w.horizon one
    (num 4*level s x t B + num 9*loss s x t B + num 60*denominator s x t B*a*totalPlaceCount x)

theorem unit_class_of_observation
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (pos : Γ ⊢[PRAAx] le one B)
    (obs : Γ ⊢[PRAAx] unitObservation q B) :
    Γ ⊢[PRAAx] unitClassTest q B := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder B
  let x := cutoffCoordinate
  let I := fieldDiscriminant s
  let a := x*z.base
  let c := totalPlaceCount x
  let D := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let M := (unitPrice q B).mesh
  let L := (unitPrice q B).horizon
  let J := jet M L E (periodAt s x t I M L) a
  let w := column M L
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have disc := (field_of_supply q q.tailOrder hN).impI.ofNil.impE guard
  have win := (unit_price_window q B guard).andE₂.andE₂.andE₂
  have high := class_upper s x t B I M L one (num 4*level s x t B + num 9*loss s x t B +
    num 60*D*a*c) (query_modulus q) (query_right_modulus q) src guard.andE₂.andE₂
    guard.andE₂.andE₁ pos (.andI disc.andE₁ disc.andE₂.andE₁) win.andE₁ win.andE₂ obs
  exact unit_net_of_class_upper E (fact L) D z.lifts c J a (logNum M (fact L) z.exceptionPrime)
    (fact z.far) (z.baseLogDen*z.baseLogDen) (level s x t B) (loss s x t B)
    (classOne z w z.far (var 0)) (unitLoss z w (unitRange q B))
    (unit_loss_at_price q B hN guard) high

#print axioms unit_class_of_observation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
