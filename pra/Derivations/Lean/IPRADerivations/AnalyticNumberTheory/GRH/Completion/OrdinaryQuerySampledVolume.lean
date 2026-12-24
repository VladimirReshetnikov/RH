import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCompensatedVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetPi
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSampledLift

/-! # An ordinary volume test using later observations

Choose the two observation stages and the denominator of the center
independently, subject to lower bounds. A single logarithm estimate
for the resulting rational product then pays the ordinary volume
test at the harmonic ceiling of the unmodified lift norm. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open Products (fact)
open RationalLogarithmRate (under_harmonic_ceiling)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCompensatedLift (sampled cancel_sampled)
open TerminalRateDirection (jets)
open TerminalRateHeckeBudget (arch)
open TerminalRateJetCenter (precision sample)
open TerminalRateJetPi (exponent exponent_lower laterDenominator laterNumerator)
open TerminalRateJetPrice (weight centerPos centerNeg)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def sampleClocks (i j G : PTm 1) :=
  let x := cutoffCoordinate
  le (piPrecision q.movingInputs x) i ⋏ le (precision x) j ⋏ le (unit (precision x)) G

def sampledVolume (i j G : PTm 1) :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  let S := F.scale q
  let W := arch (S.U*S.F) z.placeCount z.lifts z.base
  sampled (zabs (numeratorOf w.lifts)) (denominatorOf w.lifts)
    (laterDenominator s x t (fieldDiscriminant s) i) (laterNumerator s x t i)
    (fact z.far) (levelPower (fullCount s.leftModulus x)) S.F (weight s x t)
    G z.rank (F.degree*w.dimension) (w.upperBudget q) W (sample s j G)

theorem volume_of_sampled (i j G : PTm 1) (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension)
    (hy : Γ ⊢[PRAAx] nonzero w.lifts) (clocks : Γ ⊢[PRAAx] sampleClocks q i j G)
    (cap : Γ ⊢[PRAAx] w.sampledVolume q i j G) :
    Γ ⊢[PRAAx] w.volumeTest q (w.volumeCeiling q) := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let F := w.factors
  let B := F.precision q
  let z := principalData q q.tailOrder B
  let S := F.scale q
  let W := arch (S.U*S.F) z.placeCount z.lifts z.base
  let c := F.price q
  let L := c.horizon
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have price := w.principal_bounds q hN guard
  ipra_rcases w.volume_margins q guard he hv price.andE₁ as ⟨hd,pad,hr,hm,room⟩
  unfold sampleClocks at clocks
  ipra_rcases clocks as ⟨hi,hj,hg⟩
  have inv := TerminalRateJetPi.at_sample s x t B I c.mesh L i (le_trans hr hm) hi
    price.andE₂.andE₂.andE₂.andE₁
  have center := TerminalRateJetCenter.at_sample s x t L j G high src.andE₂ price.andE₂.andE₁ hj hg
  have hp := (exponent_lower s x t (query_modulus q) high).andE₂
  have den : Γ ⊢[PRAAx] le one (denominatorOf w.lifts) := Common.one_le_succ _
  refine .andI (under_harmonic_ceiling hd hd hy den) ?_
  exact cancel_sampled (zabs (numeratorOf w.lifts)) (denominatorOf w.lifts)
    (laterDenominator s x t I i) (laterNumerator s x t i) S.K F.power
    (fact z.far) (levelPower (fullCount s.leftModulus x)) c.mesh (fact L)
    (weight s x t) (centerPos s x t L) (centerNeg s x t L) z.rank F.degree w.dimension
    (w.upperBudget q) W (jets s x t B I c.mesh L) G (exponent s x) (pw x (num 6)) (sample s j G)
    hy den hd (factorial_positive _) (factorial_positive _) (le_trans (unit_positive _) hg)
    hr hp hm pad room center.andE₁ inv cap

#print axioms volume_of_sampled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
