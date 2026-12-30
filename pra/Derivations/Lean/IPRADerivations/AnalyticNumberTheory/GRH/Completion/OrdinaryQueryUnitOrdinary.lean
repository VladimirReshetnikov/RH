import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySpecialPrimes
import IPRADerivations.Foundations.SignedUnitNetCut

/-! # The rational unit restricted to ordinary primes

The exceptional level term is retained in full even if the level prime
itself belongs to a special residue class. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SignedNetBudget (unitNet unit_net_cut)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open Primes (prime)
open TerminalAmountReserve (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainWeight (column)
open TerminalJoinNearBound (loss)
open TerminalOriginalGainTranspose (classOne)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)} (q : Request) (B : PTm 1)

def unitOrdinaryTest :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder B
  let a := x*z.base
  let E := levelPower (fullCount s.leftModulus x)
  let H := z.baseLogDen*z.baseLogDen
  let M := (unitPrice q B).mesh
  let L := (unitPrice q B).horizon
  let u := ordinaryColumn z.lifts (column M L)
  let J := jet M L E (periodAt s x t (fieldDiscriminant s) M L) a
  unitNet E (fact L) (denominator s x t B) z.lifts (totalPlaceCount x) J a
    (logNum M (fact L) z.exceptionPrime) (fact z.far) H (level s x t B) (loss s x t B)
    (classOne z u z.far (var 0))
    (unitLoss z u z.far+fact z.far*H*unitLevelCredit z M L)

theorem unit_class_of_ordinary
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (pos : Γ ⊢[PRAAx] le one B)
    (ordinary : Γ ⊢[PRAAx] unitOrdinaryTest q B) :
    Γ ⊢[PRAAx] unitClassTest q B := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder B
  let a := x*z.base
  let E := levelPower (fullCount s.leftModulus x)
  let H := z.baseLogDen*z.baseLogDen
  let M := (unitPrice q B).mesh
  let L := (unitPrice q B).horizon
  let w := column M L
  let u := ordinaryColumn z.lifts w
  let J := jet M L E (periodAt s x t (fieldDiscriminant s) M L) a
  have cert := ((prime_of_supply q q.tailOrder B hN).impI.ofNil.impE guard).andE₂.andE₂
  have hp : Γ ⊢[PRAAx] prime z.exceptionPrime := prime_of_test cert.andE₁
  have inside : Γ ⊢[PRAAx] lt z.exceptionPrime (unitRange q B) := le_add_right _ _
  have eq := unit_loss_split z M L (unitRange q B) hp cert.andE₂.andE₁ inside
  have cut := unit_special_primes q B M L guard pos
  have paid := unit_net_cut E (fact L) (denominator s x t B) z.lifts (totalPlaceCount x) J a
    (logNum M (fact L) z.exceptionPrime) (fact z.far) H (level s x t B) (loss s x t B)
    (classOne z w z.far (var 0)) (unitLoss z w z.far)
    (classOne z u z.far (var 0)) (unitLoss z u z.far)
    (fact z.far*H*unitLevelCredit z M L) cut ordinary
  exact le_congr (.eqRefl _) (congrAdd (congrAdd (.eqRefl _)
    (congrMul (.eqRefl _) eq.eqSymm)) (.eqRefl _)) paid

#print axioms unit_class_of_ordinary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
