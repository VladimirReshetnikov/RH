import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClearingPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourceVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSampledWitness

/-! # Constructing the ordinary lift from the source samples

The lift depends only on the dimension, degree and source data.
The rank and Gram factor can be supplied after choosing the lift. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open CubicLogarithmBudget (sourceCost sourceScale)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RationalPrimeValuation (nonzero)
open TerminalRateCompensatedLift (sampledWitness sampled_witness)
open TerminalRateJetCenter (precision sample)
open TerminalRateJetPi (exponent grid_positive laterDenominator laterNumerator)
open TerminalRateJetPrice (weight)

variable {Γ : List (Fm PTm 1)} (q : Request)

def sourceLift (v e i j G J : PTm 1) :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder one
  let C := z.placeCount*z.lifts*z.base
  let K := z.placeCount*x*z.base
  sampledWitness (laterDenominator s x t (fieldDiscriminant s) i) (laterNumerator s x t i)
    (levelPower (fullCount s.leftModulus x)) (weight s x t) G z.rank (e*z.lifts*v)
    (sourceCost z.base J z.lifts C K) (sourceScale z.base J z.lifts) (sample s j G)

private theorem source_jet_positive (i : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hi : Γ ⊢[PRAAx] le (piPrecision q.movingInputs cutoffCoordinate) i) :
    let s := q.movingInputs
    let x := cutoffCoordinate
    let t := movingOrder q.tailOrder
    Γ ⊢[PRAAx] le one (laterDenominator s x t (fieldDiscriminant s) i) ⋏
      le one (laterNumerator s x t i) := by
  intro s x t
  let I := fieldDiscriminant s
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have disc := (Prf.impI (field_of_supply q q.tailOrder hN)).ofNil.impE guard
  have price := TerminalRateJetPrice.at_price s x t one I zero zero
    (query_modulus q) src guard.andE₂.andE₂ guard.andE₂.andE₁ (le_refl _)
    (.andI disc.andE₁ disc.andE₂.andE₁)
  have data := price.andE₂.andE₂.andE₂.andE₂
  have grid := (grid_positive (exponent s x) i hi).andE₂.andE₂
  refine .andI ?_ (pw_one_le grid.andE₁ _)
  dsimp only [laterDenominator,TerminalRateJetReciprocal.jetProduct]
  exact Common.one_le_mul _ _ (Common.one_le_mul _ _
    (pw_one_le (Common.one_le_mul _ _ (pw_one_le (factorial_positive _) _)
      (pw_one_le (factorial_positive _) _)) _)
    (pw_one_le (Common.one_le_mul _ _ data.andE₁ grid.andE₂) _))
    (pw_one_le data.andE₂.andE₁ _)

theorem source_lift_scales (j G J : PTm 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (pos : Γ ⊢[PRAAx] le (unit j) G)
    (high : Γ ⊢[PRAAx] le (num 192) J) :
    let z := principalData q q.tailOrder one
    Γ ⊢[PRAAx] le one (levelPower (fullCount q.movingInputs.leftModulus cutoffCoordinate)) ⋏
      le one G ⋏ le one (sourceScale z.base J z.lifts) := by
  intro z
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have hf := (cofinal_count_bounds s x t large src.andE₁.andE₁ (modulus_six q)).andE₁
  have he : Γ ⊢[PRAAx] le one (levelPower (fullCount s.leftModulus x)) :=
    Common.one_le_mul _ _ Common.one_le_two hf
  have hg := le_trans (unit_positive j) pos
  have ht := Common.one_le_mul _ _ (le_trans (Common.one_le_succ (num 191)) high)
    (factorial_positive (J*succ z.base))
  have hm : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have hr : Γ ⊢[PRAAx] le one (sourceScale z.base J z.lifts) :=
    Common.one_le_mul _ _ hm (Common.one_le_mul _ _ (Common.one_le_mul _ _ ht ht) ht)
  exact .andI he (.andI hg hr)

theorem sourceLift_volume (r v e g i j G J : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (clocks : Γ ⊢[PRAAx] NormPair.sampleClocks q i j G)
    (high : Γ ⊢[PRAAx] le (num 192) J) :
    Γ ⊢[PRAAx] (clearingPair q r v e g (sourceLift q v e i j G J)).sourceVolume q i j G J := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder one
  let C := z.placeCount*z.lifts*z.base
  let K := z.placeCount*x*z.base
  have scales := source_lift_scales q (precision cutoffCoordinate) G J guard clocks.andE₂.andE₂ high
  have jet := source_jet_positive q i hN guard clocks.andE₁
  exact (sampled_witness (laterDenominator s x t (fieldDiscriminant s) i)
    (laterNumerator s x t i) (levelPower (fullCount s.leftModulus x)) (weight s x t)
    G z.rank (e*z.lifts*v) (sourceCost z.base J z.lifts C K)
    (sourceScale z.base J z.lifts) (sample s j G) jet.andE₁ jet.andE₂ scales.andE₁
      scales.andE₂.andE₁ scales.andE₂.andE₂).andE₁

/-- At the first admissible sampling stages the volume test needs only
the supply guard and positivity of the degree and dimension. -/
theorem sourceLift_test (r v e g : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one e) (hv : Γ ⊢[PRAAx] le one v) :
    let i := piPrecision q.movingInputs cutoffCoordinate
    let j := precision cutoffCoordinate
    let y := sourceLift q v e i j (unit j) (num 192)
    let w := clearingPair q r v e g y
    Γ ⊢[PRAAx] nonzero y ⋏ w.volumeTest q (w.volumeCeiling q) := by
  intro i j y w
  have clocks : Γ ⊢[PRAAx] NormPair.sampleClocks q i j (unit j) :=
    .andI (le_refl _) (.andI (le_refl _) (le_refl _))
  have cap := sourceLift_volume q r v e g i j (unit j) (num 192) hN guard clocks (le_refl _)
  have hy := w.source_positive q i j (unit j) (num 192) guard cap
  exact .andI hy (w.volume_of_source q i j (unit j) (num 192) hN guard he hv hy clocks
    (le_refl _) cap)

#print axioms source_lift_scales
#print axioms sourceLift_volume
#print axioms sourceLift_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
