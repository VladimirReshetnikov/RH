import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCenteredPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalCofinal

/-! # Pay the Gram comparison from a centered prime estimate

Use the same price mesh for the frame, the lift and the two centered
observations. The place sum and the lift then consume exactly the
two jet terms in the lower estimate for the frame. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount full_count_eq cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open TerminalDeterminantProduct (slots_le_places)
open TerminalGainArchScaledJet (jet)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (classOne)
open TerminalRateDirection (jets periodAt)
open TerminalRateJetCenter (precision)

variable {Γ : List (Fm PTm 1)} (q : Request) (M : PTm 1)

theorem cancellation_bounds (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let x := cutoffCoordinate
    let z := sampleSource q M
    let f := fullCount q.movingInputs.leftModulus x
    let a := x*z.base
    Γ ⊢[PRAAx] le one (liftCoefficient q*samplePower q*levelPower f*f*a) ⋏
      le (totalPlaceCount x) f ⋏ le (z.lifts*z.base) a := by
  intro x z f a
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let p := fieldPrime s t
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have six := modulus_six (Γ := Γ) q
  have hf := (cofinal_count_bounds s x t high src.andE₁.andE₁ six).andE₁
  have count : Γ ⊢[PRAAx] le (totalPlaceCount x) f :=
    le_congr (.eqRefl _) (full_count_eq _ _ src.andE₁.andE₁ six).eqSymm
      (slots_le_places s x t one p src.andE₁.andE₁)
  ipra_rcases TerminalGainCofinalSource.geometry s x t one p src.andE₁ src.andE₂ high (le_refl _)
    as ⟨hx,_,square,_,_,_,wide,_⟩
  have ml : Γ ⊢[PRAAx] le z.lifts x := Common.le_of_sq_le (le_trans square (mul_le_mul_right x hx))
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_mul _ _
    (le_trans (Common.one_le_succ (num 3)) hx) (le_trans (pw_one_le Common.one_le_two _) wide)
  have scales := source_lift_scales q (precision x) (unit (precision x)) (num 192) guard
    (le_refl _) (le_refl _)
  have hv : Γ ⊢[PRAAx] le one (liftCoefficient q) :=
    Common.one_le_mul _ _ scales.andE₂.andE₁
      (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) scales.andE₂.andE₂)
  have hp : Γ ⊢[PRAAx] le one (samplePower q) := Common.one_le_succ _
  refine .andI ?_ (.andI count (mul_le_mul_right _ ml))
  exact Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _
    (Common.one_le_mul _ _ hv hp) scales.andE₁) hf) ha

theorem place_of_centered
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (far : Γ ⊢[PRAAx] le (sampleSource q M).far (sampleSource q M).exceptionPrime)
    (test : Γ ⊢[PRAAx] centeredTest q M) :
    let c := (orderPair q M).factors.price q
    Γ ⊢[PRAAx] placeTest q M c.mesh c.horizon := by
  intro c
  let x := cutoffCoordinate
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let z := sampleSource q M
  let w := orderPair q M
  let K := (w.factors.scale q).K
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let a := x*z.base
  let I := fieldDiscriminant s
  let H := jet c.mesh c.horizon E (periodAt s x t I c.mesh c.horizon) a
  let J := jets s x t (w.factors.precision q) I c.mesh c.horizon
  let X := classOne z (column c.mesh c.horizon) (orderLimit q M) (var 0)
  let δ := retainedDiscount q M (column c.mesh c.horizon) (orderLimit q M)
  have bounds := cancellation_bounds q M guard
  have power := sample_power_eq q (sample_rank_positive q M guard)
  exact GramPriceCancellation.compare K (liftCoefficient q) (orderScale q M) (fact c.horizon)
    (samplePower q) (fact z.far) E z.rank (totalPlaceCount x) z.lifts a z.base f
    (unit (precision x)) (liftSourceCost q) X H J (logNum c.mesh (fact c.horizon) z.exceptionPrime)
    δ (liftOrder q one (samplePower q)) (w.framePrice q)
    (Common.one_le_mul _ _ (Common.one_le_succ _) (factorial_positive _)) bounds.andE₁ power
    bounds.andE₂.andE₁ bounds.andE₂.andE₂ (sample_class_upper q M hN guard far test)
    (w.lift_order_upper q one (samplePower q) hN guard) (frame_lower q M guard)

#print axioms cancellation_bounds
#print axioms place_of_centered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
