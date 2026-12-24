import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampledVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSampledCost
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.CubicLogarithmMeshes

/-! # A volume estimate independent of the principal mesh

Use a harmonic approximation to the base logarithm on any mesh of
at least 192. The assertion about the lift product involves neither
the Gram norm nor the later factorial scales. The only relation
between the two sampling stages and the center denominator is that
each must exceed its own threshold. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open CubicLogarithmBudget (paid_on_mesh sourceCost sourceScale)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleMultiple (weightBaseHorizon weight_base_window)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_conductor)
open Products (fact)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCompensatedLift (sampledCost sampled_of_cost)
open TerminalRateHeckeBudget (arch cofinal_rank_bounds)
open TerminalRateJetCenter (sample)
open TerminalRateJetPi (laterDenominator laterNumerator)
open TerminalRateJetPrice (weight)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def sourceVolume (i j G M : PTm 1) :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder one
  let C := z.placeCount*z.lifts*z.base
  let K := z.placeCount*x*z.base
  sampledCost (zabs (numeratorOf w.lifts)) (denominatorOf w.lifts)
    (laterDenominator s x t (fieldDiscriminant s) i) (laterNumerator s x t i)
    (levelPower (fullCount s.leftModulus x)) (weight s x t) G z.rank (w.degree*z.lifts*w.dimension)
    (sourceCost z.base M z.lifts C K) (sourceScale z.base M z.lifts) (sample s j G)

theorem source_positive (i j G M : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (cap : Γ ⊢[PRAAx] w.sourceVolume q i j G M) :
    Γ ⊢[PRAAx] nonzero w.lifts := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have hf := (cofinal_count_bounds s x t large src.andE₁.andE₁ (modulus_six q)).andE₁
  have he : Γ ⊢[PRAAx] le one (levelPower (fullCount s.leftModulus x)) :=
    Common.one_le_mul _ _ Common.one_le_two hf
  exact (RationalLogarithmRate.weighted_positive he cap).andE₁

theorem sampled_of_source (i j G M : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hg : Γ ⊢[PRAAx] le one G) (high : Γ ⊢[PRAAx] le (num 192) M)
    (cap : Γ ⊢[PRAAx] w.sourceVolume q i j G M) :
    Γ ⊢[PRAAx] w.sampledVolume q i j G := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let F := w.factors
  let B := F.precision q
  let z := principalData q q.tailOrder B
  let S := F.scale q
  let T := S.U*S.F
  let C := z.placeCount*z.lifts*z.base
  let K := z.placeCount*x*z.base
  let W := arch T z.placeCount z.lifts z.base
  let R := sourceScale z.base M z.lifts
  let Q := sourceCost z.base M z.lifts C K
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have mesh : Γ ⊢[PRAAx] le (num 72) B := Common.succ_le_succ (le_add_right _ _)
  have range := fixed_conductor s x t src.andE₁ src.andE₂ large
  have win := weight_base_window z.conductor z.far range.andE₁
    (le_trans range.andE₁ range.andE₂) range.andE₂
  have hb := le_trans (pw_one_le Common.one_le_two _) win.andE₂.andE₁
  have later : Γ ⊢[PRAAx] le (B*succ z.base) (weightBaseHorizon B z.far) :=
    le_trans (mul_le_mul_left B win.andE₂.andE₂) (le_succ_self _)
  have ranks := cofinal_rank_bounds s x t B (fieldPrime s t) src.andE₁ src.andE₂ large (Common.one_le_succ _)
  have hm : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have small : Γ ⊢[PRAAx] le K (z.lifts*C) := by
    have sq : Γ ⊢[PRAAx] le x (z.lifts*z.lifts) := ranks.andE₂.andE₂
    unfold K C
    ipra_le 𝔞 (z.placeCount*z.base)*sl sq
  have paid := paid_on_mesh z.base M B (weightBaseHorizon B z.far) z.lifts z.rank T C K
    (T*z.placeCount*x*z.base) hb high mesh later hm ranks.andE₁ small (by unfold K; ipra_ring)
  have fit : Γ ⊢[PRAAx] le (T*Q) (R*(num 107*W+num 192*z.rank*w.upperBudget q)) := by
    refine le_congr (.eqRefl _) (congrMul (.eqRefl _) (congrAdd (congrMul (.eqRefl _) ?_) (.eqRefl _)))
      paid.andE₂
    unfold W arch C QuarticTaylorBudgets.strictBinaryLength
    ipra_ring
  exact sampled_of_cost (zabs (numeratorOf w.lifts)) (denominatorOf w.lifts)
    (laterDenominator s x t (fieldDiscriminant s) i) (laterNumerator s x t i)
    (fact z.far) (levelPower (fullCount s.leftModulus x)) S.F (weight s x t)
    G z.rank (F.degree*w.dimension) (w.upperBudget q) W Q R (sample s j G)
    (factorial_positive _) (factorial_positive _) hg paid.andE₁ fit cap

theorem volume_of_source (i j G M : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension)
    (hy : Γ ⊢[PRAAx] nonzero w.lifts) (clocks : Γ ⊢[PRAAx] sampleClocks q i j G)
    (high : Γ ⊢[PRAAx] le (num 192) M) (cap : Γ ⊢[PRAAx] w.sourceVolume q i j G M) :
    Γ ⊢[PRAAx] w.volumeTest q (w.volumeCeiling q) :=
  w.volume_of_sampled q i j G hN guard he hv hy clocks
    (w.sampled_of_source q i j G M guard (le_trans (unit_positive _) clocks.andE₂.andE₂) high cap)

#print axioms source_positive
#print axioms sampled_of_source
#print axioms volume_of_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
