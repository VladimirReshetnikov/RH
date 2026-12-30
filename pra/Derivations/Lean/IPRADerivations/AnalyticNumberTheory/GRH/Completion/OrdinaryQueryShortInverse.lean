import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPriceCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramInverse

/-! # A lower estimate for the sampled short ratio

The reciprocal of the short ratio can be priced at any principal
clock. Retain both jet terms and both level powers at that clock. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 65200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra

open LeanProofs.IPRA.Analysis
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderHarmonicBound (logNum)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open Products (fact)
open RationalLogarithmRate (under weighted_witness_code)
open TerminalGainArchActualPrice (rowDemand)
open TerminalGainArchBranchReserve (overhead)
open TerminalGainArchCofinal (level)
open TerminalGainArchScaledJet (jet)
open TerminalRateDiagramBalance (charge inverseColumn under_inverse)
open TerminalRateDiagramPrice (numerator denominator inverse_at_price)
open TerminalRateDiagramRows (boxes factorialProduct factorialSum factors_reciprocal)
open TerminalRateDirection (periodAt jets)
open TerminalRateDirectionBalance (diagram)
open TerminalRateHeckeBudget (jet_mesh_room)
open TerminalRateJetCenter (precision sample)
open TerminalRateJetPi (exponent exponent_lower grid_positive)
open TerminalRateJetPrice (centerPos centerNeg diagramClocks)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def shortInversePrice :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder one
  let f := fullCount s.leftModulus x
  let c := totalPlaceCount x
  let E := levelPower f
  let a := x*z.base
  let h := f*z.lifts*pw (auxiliaryRank x) (num 8)
  let I := fieldDiscriminant s
  let fee := w.factors.price q
  let M := fee.mesh
  let L := fee.horizon
  let H := jet M L E (periodAt s x t I M L) a
  let J := jets s x t (w.factors.precision q) I M L
  inverseColumn (fact L) (z.lifts*(c*H+z.rank*J)) E h (a*c)
    (logNum M (fact L) z.exceptionPrime) (f*a)

theorem short_inverse
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let E := levelPower (fullCount q.movingInputs.leftModulus cutoffCoordinate)
    let L := (w.factors.price q).horizon
    Γ ⊢[PRAAx] under (shortDen q) (shortNum q) (E*fact L) (w.shortInversePrice q) := by
  intro E L
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let D := fieldDiscriminant s
  let z := principalData q q.tailOrder one
  let f := fullCount s.leftModulus x
  let c := totalPlaceCount x
  let a := x*z.base
  let h := f*z.lifts*pw (auxiliaryRank x) (num 8)
  let i := piPrecision s x
  let j := precision x
  let G := unit j
  let p := level s x t D
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t)
  let S := boxes s x t
  let U := numerator (factorialProduct s x t) I D p E S h i
  let Y := denominator p E S (a*c) i
  let B := w.factors.precision q
  let M := (w.factors.price q).mesh
  let F := fact L
  let R := diagram s x t B D M L
  let cp := centerPos s x t L
  let cn := centerNeg s x t L
  let r := pw x (num 6)
  let k := exponent s x
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have six := modulus_six (Γ := Γ) q
  have portion := (TerminalGainArchPlacePartition.cofinal s x t places src.andE₁.andE₁ six).andE₂
  have count := (cofinal_count_bounds s x t places src.andE₁.andE₁ six).andE₁
  have he : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ Common.one_le_two count
  have ht : Γ ⊢[PRAAx] le one B := Common.one_le_succ _
  have bounds := w.principal_bounds q hN guard
  have mesh := jet_mesh_room s x t one p one M src.andE₁ src.andE₂ six places (le_refl _) bounds.andE₁
  have hm := le_trans mesh.andE₁ mesh.andE₂.andE₁
  have wide := exponent_lower s x t (query_modulus q) places
  have center := TerminalRateJetCenter.at_sample s x t L j G places src.andE₂ bounds.andE₂.andE₁
    (le_refl _) (le_refl _)
  have clocks := bounds.andE₂.andE₂.andE₂.andE₂
  dsimp only [diagramClocks] at clocks
  ipra_rcases clocks as ⟨hI,hD,hp,fr,fi,fd,fp,fP,fQ,eq⟩
  ipra_rcases TerminalRateDiagramRows.cofinal s x t B p zero zero src.andE₁ src.andE₂ six places ht
    as ⟨len,_,_,ok⟩
  have shape : Γ ⊢[PRAAx] le S (r*(f*a)) := le_congr (.eqRefl _) (mul_assoc _ _ _) len
  have dim := le_trans shape (mul_le_mul_right (f*a) wide.andE₂)
  have row := TerminalRateDiagramRows.factors s x t B D M L hm portion ok fr
  have rev := factors_reciprocal s x t M L hm ok fr
  have paid := inverse_at_price (factorialProduct s x t) I D p E S h (a*c) R
    (factorialSum s x t M L) (periodAt s x t D M L) M L cp cn k i (f*a)
    hm hI hD hp (le_trans wide.andE₁ wide.andE₂) dim (le_refl _) fi fd fp fP fQ rev row.andE₁ eq
  have grid := (grid_positive (Γ := Γ) k i (le_refl _)).andE₂.andE₂
  have hy : Γ ⊢[PRAAx] le one Y :=
    Common.one_le_mul _ _ (pw_one_le grid.andE₁ _) (pw_one_le hp _)
  have hu : Γ ⊢[PRAAx] le one U :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _
      (pw_one_le rev.andE₁.andE₂ _)
      (pw_one_le (Common.one_le_mul _ _ hI grid.andE₂) _))
      (pw_one_le hD _)) (pw_one_le hp _)
  let β := charge E S G (overhead x z.lifts) (pw x (num 99)) (sample s j G)
  have cap := (weighted_witness_code β he (unit_positive j) hy hu).andE₂
  have horizon := (w.factors.price_window q guard).andE₂.andE₂.andE₂.andE₂
  have rows : Γ ⊢[PRAAx] le (M*rowDemand z.base) L :=
    le_trans (mul_le_mul_left M (le_trans (le_add_left _ _)
      (le_trans (le_add_right _ _) (le_add_right _ _)))) horizon
  have lower := TerminalRateDiagramLower.cofinal s x t B D M L src.andE₁ src.andE₂ six places ht hm rows
  have hx := (TerminalGainCofinalSource.geometry s x t B p src.andE₁ src.andE₂ places ht).andE₁
  have spare : Γ ⊢[PRAAx] le (num 4) (pw x (num 99)) :=
    le_trans hx (le_base_pw (Common.one_le_succ (num 98)))
  have slots : Γ ⊢[PRAAx] le (a*c) (f*a) :=
    le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right a (cancellation_bounds q M guard).andE₂.andE₁)
  exact under_inverse (shortNum q) (shortDen q) U Y M F R E S h (a*c) (logNum M F p) cp cn r G
    (overhead x z.lifts) (pw x (num 99)) (f*a) (TerminalRateDiagramLower.main s x t B D M L)
    (sample s j G) he mesh.andE₁ (factorial_positive _) (unit_positive _) spare mesh.andE₂.andE₁
    shape slots lower center.andE₁ paid cap

#print axioms short_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
