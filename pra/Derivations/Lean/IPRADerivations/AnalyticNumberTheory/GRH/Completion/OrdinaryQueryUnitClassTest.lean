import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassPrefix
import IPRADerivations.Foundations.SignedUnitNet

/-! # The exact natural inequality for the unit at full rank

The class-one sum stops at the far cutoff. Retain the original loss
row through the level prime. All logarithms, including the one in
the period, are read at the same mesh and horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 4650000
set_option maxRecDepth 51000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedNetBudget (unitNet unit_net_iff)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open RationalGaussianEmbedding (scalarOne)
open RationalSupMetric (denominatorOf)
open TerminalAmountReserve (level)
open TerminalDeterminantProduct (principalPrice valuationClearing valuationRow)
open TerminalGainArchScaledJet (jet)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column)
open TerminalJoinNearBound (loss)
open TerminalOriginalGainTranspose (classOne)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)} (q : Request) (B : PTm 1)

def unitRange :=
  count (principalData q q.tailOrder B) + succ (denominatorOf scalarOne)

def unitPrice :=
  let s := q.movingInputs
  let z := principalData q q.tailOrder B
  principalPrice s (movingOrder q.tailOrder) B (fieldDiscriminant s)
    (valuationClearing z one) one one (valuationRow z scalarOne one one)
    (succ (denominatorOf scalarOne))

def unitClassTest :=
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
  let J := jet M L E (periodAt s x t (fieldDiscriminant s) M L) a
  unitNet E (fact L) (denominator s x t B) z.lifts (totalPlaceCount x) J a
    (logNum M (fact L) z.exceptionPrime) (fact z.far) H (level s x t B) (loss s x t B)
    (classOne z w z.far (var 0)) (unitLoss z w (unitRange q B))

theorem unit_net_iff_class
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (pos : Γ ⊢[PRAAx] le one B) :
    (Γ ⊢[PRAAx] unitPrincipalNet q B) ↔ (Γ ⊢[PRAAx] unitClassTest q B) := by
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
  let J := jet M L E (periodAt s x t (fieldDiscriminant s) M L) a
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have large := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have ok := valid_source s t B (fieldPrime s t) (query_modulus q) src large pos
  have far : Γ ⊢[PRAAx] le z.far z.exceptionPrime :=
    ((prime_of_supply q q.tailOrder B hN).impI.ofNil.impE guard).andE₂.andE₂.andE₂.andE₁
  have inside : Γ ⊢[PRAAx] le z.far (unitRange q B) :=
    le_trans far (le_trans (le_succ_self _) (le_add_right _ _))
  have cut := class_one_prefix z w (unitRange q B) (var 0) ok (by rw [at_variable]; exact inside)
  rw [at_variable] at cut
  refine unit_net_iff E (fact L) (denominator s x t B) z.lifts (totalPlaceCount x) J a
    (logNum M (fact L) z.exceptionPrime) (fact z.far) H (level s x t B) (loss s x t B)
    (classOne z w z.far (var 0)) (unitLoss z w (unitRange q B))
    (W := (TerminalGainFold.weighted (valuationRow z scalarOne one one) w).sum (unitRange q B) (var 0)) ?_
  have h := unit_residual (Γ := Γ) z M L (unitRange q B)
  ipra_lc [w,H] ZT.toZ_eq h + 𝔞 (z.lifts*H)*natEq cut

#print axioms unit_net_iff_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
