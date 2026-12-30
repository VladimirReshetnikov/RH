import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalWeightedWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIndependentColumns

/-! # A short column ratio at the first admissible samples

The weighted logarithm witness absorbs the level power. Its two
inputs occur in reverse order because the short column test charges
the reciprocal of the diagram product. The ratio is independent of
the Gram factor, the lift and the principal logarithm mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open GaussianCoefficientNameBounds (unit unit_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open RationalLogarithmRate (weightedWitness weighted_witness_code)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalGainArchActualPrice (meshFloor)
open TerminalGainArchBranchReserve (overhead)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateDiagramBalance (charge)
open TerminalRateDiagramPrice (numerator denominator)
open TerminalRateDiagramRows (boxes factorialProduct factors shortRatio)
open TerminalRateJetCenter (precision sample)
open TerminalRateJetPi (exponent grid_positive)

variable {Γ : List (Fm PTm 1)} (q : Request)

def shortSample : PTm 1 :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let D := fieldDiscriminant s
  let i := piPrecision s x
  let j := precision x
  let G := unit j
  let z := data s x t one zero
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let p := level s x t D
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t)
  let S := boxes s x t
  let h := f*z.lifts*pw (auxiliaryRank x) (num 8)
  let d := x*z.base*totalPlaceCount x
  let U := numerator (factorialProduct s x t) I D p E S h i
  let Y := denominator p E S d i
  weightedWitness E G Y U (charge E S G (overhead x z.lifts) (pw x (num 99)) (sample s j G))

def shortNum : PTm 1 := zabs (numeratorOf (shortSample q))

def shortDen : PTm 1 := denominatorOf (shortSample q)

theorem short_sample_ratio
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := q.movingInputs
    let x := cutoffCoordinate
    let t := movingOrder q.tailOrder
    let j := precision x
    Γ ⊢[PRAAx] shortRatio s x t (fieldDiscriminant s) (piPrecision s x) j (unit j)
      (shortNum q) (shortDen q) := by
  intro s x t j
  let i := piPrecision s x
  let G := unit j
  let D := fieldDiscriminant s
  let p := level s x t D
  let z := data s x t one zero
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t)
  let S := boxes s x t
  let h := f*z.lifts*pw (auxiliaryRank x) (num 8)
  let d := x*z.base*totalPlaceCount x
  let U := numerator (factorialProduct s x t) I D p E S h i
  let Y := denominator p E S d i
  let fee := TerminalRateSchedule.price s x t one p D zero zero
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have disc := (Prf.impI (field_of_supply q q.tailOrder hN)).ofNil.impE guard
  have price := TerminalRateJetPrice.at_price s x t one D zero zero
    (query_modulus q) src guard.andE₂.andE₂ guard.andE₂.andE₁ (le_refl _)
    (.andI disc.andE₁ disc.andE₂.andE₁)
  have hm : Γ ⊢[PRAAx] le one fee.mesh := le_trans (by ipra_le! using [meshFloor]) price.andE₁
  have clocks := price.andE₂.andE₂.andE₂.andE₂
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have six := modulus_six (Γ := Γ) q
  have portion := (TerminalGainArchPlacePartition.cofinal s x t places src.andE₁.andE₁ six).andE₂
  have count := (cofinal_count_bounds s x t places src.andE₁.andE₁ six).andE₁
  have he : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ Common.one_le_two count
  have geo := TerminalRateDiagramRows.cofinal s x t one p zero zero src.andE₁ src.andE₂ six
    places (le_refl _)
  have row := factors s x t one D fee.mesh fee.horizon hm portion geo.andE₂.andE₂.andE₂
    clocks.andE₂.andE₂.andE₂.andE₁
  have grid := (grid_positive (Γ := Γ) (exponent s x) i (le_refl _)).andE₂.andE₂
  have hp := clocks.andE₂.andE₂.andE₁
  let β := charge E S G (overhead x z.lifts) (pw x (num 99)) (sample s j G)
  have hy : Γ ⊢[PRAAx] le one Y :=
    Common.one_le_mul _ _ (pw_one_le grid.andE₁ _) (pw_one_le hp _)
  have hu : Γ ⊢[PRAAx] le one U :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _
      (pw_one_le row.andE₂.andE₁.andE₁ _)
      (pw_one_le (Common.one_le_mul _ _ clocks.andE₁ grid.andE₂) _))
      (pw_one_le clocks.andE₂.andE₁ _)) (pw_one_le hp _)
  exact (weighted_witness_code β he (unit_positive j) hy hu).andE₁

#print axioms short_sample_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
