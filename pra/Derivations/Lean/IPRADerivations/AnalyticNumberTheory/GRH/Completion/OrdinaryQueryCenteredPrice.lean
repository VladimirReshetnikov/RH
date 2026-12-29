import IPRADerivations.Analysis.LinearAlgebra.Gram.GramPriceCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPlaceInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassUpper

/-! # A centered comparison at the chosen pair's mesh

The error allowance includes the retained prime charges. Its common
scale clears the sample power and the factorial of the horizon.
The signed observations already use the short prefix of the class sum. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open CubicLogarithmBudget (sourceCost sourceScale)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GaussianCoefficientNameBounds (unit)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open TerminalGainArchScaledJet (jet)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (classOne)
open TerminalRateDirection (periodAt)
open TerminalRateJetCenter (precision)

variable {Γ : List (Fm PTm 1)} (q : Request) (M : PTm 1)

def liftCoefficient :=
  let z := principalData q q.tailOrder one
  unit (precision cutoffCoordinate)*(num 64*sourceScale z.base (num 192) z.lifts)

def liftSourceCost :=
  let x := cutoffCoordinate
  let z := principalData q q.tailOrder one
  sourceCost z.base (num 192) z.lifts (z.placeCount*z.lifts*z.base) (z.placeCount*x*z.base)

def centeredScale :=
  let c := (orderPair q M).factors.price q
  liftCoefficient q*orderScale q M*samplePower q*fact c.horizon

def centeredPrice :=
  let x := cutoffCoordinate
  let z := sampleSource q M
  let w := (orderPair q M).factors
  let c := w.price q
  let δ := retainedDiscount q M (column c.mesh c.horizon) (orderLimit q M)
  GramPriceCancellation.allowance (w.scale q).K (liftCoefficient q) (orderScale q M)
    (fact c.horizon) (samplePower q) z.lifts (x*z.base) (fullCount q.movingInputs.leftModulus x)
    (unit (precision x)) (liftSourceCost q) δ

def centeredTest :=
  let w := (orderPair q M).factors
  let c := w.price q
  TerminalRateClassTransfer.test q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)
    (w.precision q) c.mesh c.horizon (centeredScale q M) (centeredPrice q M)

theorem sample_class_upper
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (far : Γ ⊢[PRAAx] le (sampleSource q M).far (sampleSource q M).exceptionPrime)
    (test : Γ ⊢[PRAAx] centeredTest q M) :
    let s := q.movingInputs
    let x := cutoffCoordinate
    let t := movingOrder q.tailOrder
    let z := sampleSource q M
    let w := (orderPair q M).factors
    let c := w.price q
    let a := x*z.base
    let u := totalPlaceCount x
    let S := fact z.far
    let E := levelPower (fullCount s.leftModulus x)
    let F := fact c.horizon
    let K := (w.scale q).K
    let H := jet c.mesh c.horizon E (periodAt s x t (fieldDiscriminant s) c.mesh c.horizon) a
    let X := classOne z (column c.mesh c.horizon) (orderLimit q M) (var 0)
    let r := centeredScale q M
    Γ ⊢[PRAAx] le (K*r*(S*u*E*a*logNum c.mesh F z.exceptionPrime+E*z.lifts*X))
      (K*r*S*u*(z.lifts*H+num 4*E*a*F)+E*S*F*centeredPrice q M) := by
  intro s x t z w c a u S E F K H X r
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have disc := (Prf.impI (field_of_supply q q.tailOrder hN)).ofNil.impE guard
  have clock := (w.price_window q guard).andE₂.andE₂.andE₂
  have bound := TerminalRateClassChange.class_upper s x t (w.precision q) (fieldDiscriminant s)
    c.mesh c.horizon r (centeredPrice q M) (query_modulus q) (query_right_modulus q)
    src guard.andE₂.andE₂ guard.andE₂.andE₁ (Common.one_le_succ _)
    (.andI disc.andE₁ disc.andE₂.andE₁) clock.andE₁ clock.andE₂ test
  have eq := sample_class_prefix q M (w.precision q) (column c.mesh c.horizon) guard far
  exact le_congr (congrMul (.eqRefl _) (congrAdd (.eqRefl _) (congrMul (.eqRefl _) eq.eqSymm)))
    (.eqRefl _) bound

#print axioms sample_class_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
