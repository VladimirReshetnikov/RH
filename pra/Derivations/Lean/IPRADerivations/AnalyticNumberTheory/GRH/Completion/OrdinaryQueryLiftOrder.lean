import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetCeiling

/-! # Upper bound on the signed lift order at the principal clock

The leading jet term uses the same factorial and mesh as the
diagram in the Gram price. The lower observation mesh contributes
its entire source credit, independently of this clock. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CubicLogarithmBudget (sourceCost sourceScale)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPlaceWeights (offWeight)
open Products (fact)
open TerminalRateDirection (jets)
open TerminalRateHeckeBudget (jet_mesh_room rank_sixth)
open TerminalRateJetCenter (precision sample)
open TerminalRateJetPi (laterDenominator laterNumerator)
open TerminalRateJetPrice (weight centerPos centerNeg)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

theorem lift_order_upper (v e : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := q.movingInputs
    let x := cutoffCoordinate
    let t := movingOrder q.tailOrder
    let z := principalData q q.tailOrder one
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let H := e*z.lifts*v
    let G := unit (precision x)
    let Q := sourceCost z.base (num 192) z.lifts (z.placeCount*z.lifts*z.base) (z.placeCount*x*z.base)
    let R := sourceScale z.base (num 192) z.lifts
    let K := G*(num 64*R)
    let fee := w.factors.price q
    let F := fact fee.horizon
    let J := jets s x t (w.factors.precision q) (fieldDiscriminant s) fee.mesh fee.horizon
    Γ ⊢[PRAAx] zle (ZT.ofNat F*(liftOrder q v e+ZT.ofNat one+ZT.ofNat (H*E*G*Q)))
      (ZT.ofNat (K*H*z.rank*J+F*(num 5*H*K*E*(f*z.base)+num 4))) := by
  intro s x t z f E H G Q R K fee F J
  let I := fieldDiscriminant s
  let p := fieldPrime s t
  let M := fee.mesh
  let L := fee.horizon
  let i := piPrecision s x
  let j := precision x
  let b := z.base
  let u := length z.places
  let y := offWeight x z.far b
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have six := modulus_six (Γ := Γ) q
  have bounds := w.principal_bounds q hN guard
  have scales := source_lift_scales q j G (num 192) guard (le_refl _) (le_refl _)
  have mesh := jet_mesh_room s x t one p one M src.andE₁ src.andE₂ six high (le_refl _) bounds.andE₁
  have hm := le_trans mesh.andE₁ mesh.andE₂.andE₁
  have rank := rank_sixth s x t one p src.andE₁ src.andE₂ high (le_refl _)
  have hu : Γ ⊢[PRAAx] le u f := (cofinal_count_bounds s x t high src.andE₁.andE₁ six).andE₂
  ipra_rcases TerminalGainCofinalSource.geometry s x t one p src.andE₁ src.andE₂ high (le_refl _)
    as ⟨_,_,_,_,_,hw,wide,_⟩
  have hb : Γ ⊢[PRAAx] le one b := le_trans (pw_one_le Common.one_le_two _) wide
  have count := le_congr (Common.mul_one_right f) (.eqRefl _) (mul_le_mul_left f hb)
  have size : Γ ⊢[PRAAx] le (u*b+monus f u*y) (f*b) := by
    exact le_congr (.eqRefl _) (((congrMul (eq_add_of_le hu) (.eqRefl b)).eqTrans
      (add_mul _ _ _)).eqSymm) (add_le_add_left (u*b) (mul_le_mul_left (monus f u) hw))
  have direct := TerminalRateJetDirect.at_sample s x t (w.factors.precision q) I M L i hm hu hw
    bounds.andE₂.andE₂.andE₂.andE₂ (le_refl _)
  have center := TerminalRateJetCenter.at_sample s x t L j G high src.andE₂ bounds.andE₂.andE₁
    (le_refl _) (le_refl _)
  exact TerminalRateJetDirect.ceiling (laterDenominator s x t I i) (laterNumerator s x t i)
    M F E (weight s x t) f J (centerPos s x t L) (centerNeg s x t L) z.rank H G Q R
    (pw x (num 6)) (f*b) (sample s j G) (factorial_positive L) scales.andE₁
    scales.andE₂.andE₁ scales.andE₂.andE₂ mesh.andE₁ rank mesh.andE₂.andE₁ size count center.andE₂ direct

#print axioms lift_order_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
