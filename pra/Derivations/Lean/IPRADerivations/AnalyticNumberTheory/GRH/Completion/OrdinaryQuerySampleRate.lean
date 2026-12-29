import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalReciprocalCeilingRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalSignedPrimeRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScalarInputs

/-! # Paying for the computed Gram factor by a signed prime sum

The lift is the reciprocal of an exponential ceiling. Charge one unit
at its own scale for rounding up. For the product charge only the net
prime orders, retaining the credit from the negative orders. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open CubicLogarithmBudget (sourceCost sourceScale)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Products (fact)
open RationalLogarithmRate (fits harmonicCeiling primeSignedPrices under_divide_ceiling
  under_signed_prescribed)
open TerminalRateCompensatedLift (sampleCharge)
open TerminalRateJetCenter (precision sample)
open TerminalRateJetPi (laterDenominator laterNumerator)
open TerminalRateJetPrice (weight)

variable {Γ : List (Fm PTm 1)} (q : Request) (r v e M N B : PTm 1)

def liftScale :=
  let z := principalData q q.tailOrder one
  let G := unit (precision cutoffCoordinate)
  let R := sourceScale z.base (num 192) z.lifts
  G*(num 64*R)*levelPower (fullCount q.movingInputs.leftModulus cutoffCoordinate)

def liftOrder :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder one
  let H := e*z.lifts*v
  let E := levelPower (fullCount s.leftModulus x)
  let i := piPrecision s x
  let j := precision x
  let G := unit j
  let Q := sourceCost z.base (num 192) z.lifts (z.placeCount*z.lifts*z.base) (z.placeCount*x*z.base)
  let R := sourceScale z.base (num 192) z.lifts
  let K := G*(num 64*R)
  let U := pw (laterDenominator s x t (fieldDiscriminant s) i) (H*z.rank)
  let V := pw (laterNumerator s x t i) (H*z.rank)
  harmonicCeiling U V K K - sampleCharge E (weight s x t) G z.rank H Q R (sample s j G)

theorem lift_scale_positive (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    Γ ⊢[PRAAx] le one (liftScale q) := by
  let j := precision cutoffCoordinate
  have h := source_lift_scales q j (unit j) (num 192) guard (le_refl _) (le_refl _)
  exact Common.one_le_mul _ _ (Common.one_le_mul _ _ h.andE₂.andE₁
    (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) h.andE₂.andE₂)) h.andE₁

def sampleBudgetAt (L : PTm 1) :=
  let w := clearingPair q r v e (chosenGram q r v e M N) (chosenLift q v e)
  let T := B*fact L
  let σ := (primeSignedPrices (sampleOrders q r v e M) B L).sum N (var 0)
  let A := liftScale q
  zle (ZT.ofNat (w.factors.scale q).K*(ZT.ofNat A*σ+ZT.ofNat T*(liftOrder q v e+ZT.ofNat one)))
    (ZT.ofNat (T*A)*(w.framePrice q-ZT.ofNat one))

theorem sample_comparison_of_budget_at (L : PTm 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hb : Γ ⊢[PRAAx] le one B) (hl : Γ ⊢[PRAAx] le (B*N) L)
    (budget : Γ ⊢[PRAAx] sampleBudgetAt q r v e M N B L) :
    Γ ⊢[PRAAx] sampleComparison q r v e M N := by
  let w := clearingPair q r v e (chosenGram q r v e M N) (chosenLift q v e)
  have hd := (w.gram_scales q guard).andE₁
  have ht := Common.one_le_mul _ _ hb (factorial_positive L)
  have rate := under_signed_prescribed (sampleOrders q r v e M) N B L hb hl
  exact fits _ _ _ (w.framePrice q-ZT.ofNat one) hd
    (under_divide_ceiling (X := sampleProduct q r v e M N) (price := liftOrder q v e)
      ht (lift_scale_positive q guard) hd rate budget)

/-- The shortest horizon suffices when no other sum shares the mesh. -/
def sampleBudget := sampleBudgetAt q r v e M N B (B*N)

theorem sample_comparison_of_budget (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hb : Γ ⊢[PRAAx] le one B) (budget : Γ ⊢[PRAAx] sampleBudget q r v e M N B) :
    Γ ⊢[PRAAx] sampleComparison q r v e M N :=
  sample_comparison_of_budget_at q r v e M N B (B*N) guard hb (le_refl _) budget

#print axioms sample_comparison_of_budget_at
#print axioms lift_scale_positive
#print axioms sample_comparison_of_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
