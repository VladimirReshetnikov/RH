import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySplitEstimates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCompensatedLift

/-! # A single rational product for the ordinary volume bound

Include the two factorial rows, the level product, the discriminant
and the rational approximation to π in the argument of the logarithm.
Only the signed center term and the two allowances remain on the right.
The upper estimate on this product is an input. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (harmonicHorizon)
open Products (fact)
open RationalLogarithmRate (harmonicCeiling under_harmonic_ceiling)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalDeterminantProduct (valuationClearing valuationRow)
open TerminalGainArchActualPrice (meshFloor)
open TerminalRateClearing (exact_scale)
open TerminalRateCompensatedLift (compensated)
open TerminalRateDirection (jets)
open TerminalRateHeckeBudget (arch cofinal_rank_bounds cubic_rank_room jet_mesh_room)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def volumeCeiling :=
  let D := (w.factors.scale q).K
  harmonicCeiling (zabs (numeratorOf w.lifts)) (denominatorOf w.lifts) D D

def compensatedVolume :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  let L := (F.price q).horizon
  let S := F.scale q
  let W := arch (S.U*S.F) z.placeCount z.lifts z.base
  compensated (zabs (numeratorOf w.lifts)) (denominatorOf w.lifts)
    (TerminalRateJetPrice.denominator s x t (fieldDiscriminant s)) (TerminalRateJetPrice.numerator s x t)
    (fact z.far) (levelPower (fullCount s.leftModulus x)) (fact L) (TerminalRateJetPrice.weight s x t)
    (TerminalRateJetPrice.centerPos s x t L) (TerminalRateJetPrice.centerNeg s x t L)
    z.rank (F.degree*w.dimension) (w.upperBudget q) W

theorem principal_bounds (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := q.movingInputs
    let x := cutoffCoordinate
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    let F := w.factors
    let B := F.precision q
    let z := principalData q q.tailOrder B
    let c := F.price q
    let M := c.mesh
    let L := c.horizon
    Γ ⊢[PRAAx] le (meshFloor s x t) M ⋏
      le (harmonicHorizon (atNear s x t)) L ⋏ le (M*succ z.base) L ⋏
      RationalLogarithmRate.under (TerminalRateJetPrice.numerator s x t)
        (TerminalRateJetPrice.denominator s x t I) (M*fact L)
        (TerminalRateJetPrice.charge s x t B I M L) ⋏
      TerminalRateJetPrice.diagramClocks s x t I M L := by
  intro s x t I F B z c M L
  let h := F.degree*F.power
  let Q := scalarPower F.normalized F.power
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have disc := (Prf.impI (field_of_supply q q.tailOrder hN)).ofNil.impE guard
  exact TerminalRateJetPrice.at_principal s t B I (valuationClearing z h) h F.rank
    (valuationRow z Q h F.rank) (succ (denominatorOf Q)) (query_modulus q) src guard.andE₂.andE₂
    guard.andE₂.andE₁ (Common.one_le_succ _) (.andI disc.andE₁ disc.andE₂.andE₁)

theorem volume_margins (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension) :
    let s := q.movingInputs
    let x := cutoffCoordinate
    let t := movingOrder q.tailOrder
    let F := w.factors
    let B := F.precision q
    let z := principalData q q.tailOrder B
    let S := F.scale q
    let T := S.U*S.F
    let W := arch T z.placeCount z.lifts z.base
    let c := F.price q
    (Γ ⊢[PRAAx] le (meshFloor s x t) c.mesh) →
    (Γ ⊢[PRAAx] le one S.K ⋏ le (num 384*T) (S.K*(F.degree*w.dimension)*W) ⋏
      le one (pw x (num 6)) ⋏ le (pw x (num 6)) c.mesh ⋏
      le (num 128*T*z.rank*TerminalRateJetPrice.weight s x t) (pw x (num 6)*W)) := by
  intro s x t F B z S T W c floor
  let p := fieldPrime s t
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have hb : Γ ⊢[PRAAx] le one B := Common.one_le_succ _
  have hd : Γ ⊢[PRAAx] le one S.K := (exact_scale s x t B src.andE₁ src.andE₂ large hb).andE₁
  have six := modulus_six (Γ := Γ) q
  have mesh := jet_mesh_room s x t B p T c.mesh src.andE₁ src.andE₂ six large hb floor
  have hk : Γ ⊢[PRAAx] le one z.rank :=
    (cofinal_rank_bounds s x t B p src.andE₁ src.andE₂ large hb).andE₁
  have room : Γ ⊢[PRAAx] le (num 384*T*z.rank) W :=
    cubic_rank_room s x t B p T src.andE₁ src.andE₂ large hb
  have pos : Γ ⊢[PRAAx] le one (S.K*(F.degree*w.dimension)) :=
    Common.one_le_mul _ _ hd (Common.one_le_mul _ _ (Common.one_le_mul _ _ he (pw_one_le Common.one_le_two _)) hv)
  have pad : Γ ⊢[PRAAx] le (num 384*T) (S.K*(F.degree*w.dimension)*W) := by
    exact le_trans (le_congr (Common.mul_one_right (num 384*T)) (.eqRefl _)
      (mul_le_mul_left (num 384*T) hk))
      (le_trans room (le_congr (one_mul W) (.eqRefl _) (mul_le_mul_right W pos)))
  exact .andI hd (.andI pad mesh)

theorem volume_of_compensated (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension)
    (hy : Γ ⊢[PRAAx] nonzero w.lifts) (cap : Γ ⊢[PRAAx] w.compensatedVolume q) :
    Γ ⊢[PRAAx] w.volumeTest q (w.volumeCeiling q) := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let F := w.factors
  let B := F.precision q
  let z := principalData q q.tailOrder B
  let S := F.scale q
  let T := S.U*S.F
  let W := arch T z.placeCount z.lifts z.base
  let c := F.price q
  let L := c.horizon
  have inv := w.principal_bounds q hN guard
  ipra_rcases w.volume_margins q guard he hv inv.andE₁ as ⟨hd,pad,hr,hm,room⟩
  have den : Γ ⊢[PRAAx] le one (denominatorOf w.lifts) := Common.one_le_succ _
  refine .andI (under_harmonic_ceiling hd hd hy den) ?_
  exact TerminalRateCompensatedLift.cancel (zabs (numeratorOf w.lifts)) (denominatorOf w.lifts)
    (TerminalRateJetPrice.denominator s x t I) (TerminalRateJetPrice.numerator s x t)
    S.K F.power (fact z.far) (levelPower (fullCount s.leftModulus x)) c.mesh (fact L)
    (TerminalRateJetPrice.weight s x t) (TerminalRateJetPrice.centerPos s x t L)
    (TerminalRateJetPrice.centerNeg s x t L) z.rank F.degree w.dimension (w.upperBudget q)
    W (jets s x t B I c.mesh L) hy den hd (factorial_positive _) (le_trans hr hm) (factorial_positive _)
    pad (le_trans room (mul_le_mul_right W hm)) inv.andE₂.andE₂.andE₂.andE₁ cap

#print axioms principal_bounds
#print axioms volume_margins
#print axioms volume_of_compensated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
