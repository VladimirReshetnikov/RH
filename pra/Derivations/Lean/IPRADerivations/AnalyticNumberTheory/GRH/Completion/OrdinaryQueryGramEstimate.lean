import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPairedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateGramUpper
import IPRADerivations.Foundations.SignedFloorAllowance

/-! # A signed logarithm test for the Gram norm

The estimate is on the original norm, before replication over the
lift indices. A reserve of one numerator unit per selected column
and degree pays for the signed floor in the column rate. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor le_weighted_floor)
open LeanProofs.IPRA.IntOrder (zabs)
open FinalLevelPlaceCount (cofinal_count_bounds)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RationalLogarithmRate (under under_weaken)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalDeterminantProduct (columnArch columnLimit columnNumerator columnWeight)
open TerminalRateAccount (powered_gram)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateProduct (total)
open TerminalRateProjectedColumn (auxiliary)

variable {Γ : List (Fm PTm 1)}

def gramExtras (e v r K : PTm 1) (b : ZT 1) :=
  ZT.ofNat e*(ZT.ofNat (r*K)+ZT.ofNat (monus v r)*b)

private theorem rounded (e v r K W : PTm 1) (a N b : ZT 1)
    (hw : Γ ⊢[PRAAx] le one W)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat W*(a+ZT.ofNat (e*r)))
      (ZT.ofNat (e*r)*N+ZT.ofNat W*gramExtras e v r K b)) :
    Γ ⊢[PRAAx] zle a (ZT.ofNat e*total (monus v r)
      (ZT.ofNat r*(zfloor N W+ZT.ofNat K)) b (ZT.ofNat zero) (ZT.ofNat zero)) := by
  have h := le_weighted_floor W (e*r) a N (gramExtras e v r K b) hw fit
  ipra_zle [gramExtras,total] zsl h

variable (w : NormPair) (q : Request) (a : ZT 1)

def gramEstimate :=
  let F := w.factors
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let B := F.precision q
  let D := denominator s cutoffCoordinate t B
  let c := F.price q
  let W := columnWeight s c.horizon
  let N := columnNumerator s t B (fieldDiscriminant s) c.mesh c.horizon
  let b := gramExtras w.degree w.dimension w.rank (D*pw cutoffCoordinate (num 99)) (auxiliary s t B)
  under (zabs (numeratorOf w.gram)) (denominatorOf w.gram) D a ⋏
    zle (ZT.ofNat W*(a+ZT.ofNat (w.degree*w.rank)))
      (ZT.ofNat (w.degree*w.rank)*N+ZT.ofNat W*b)

theorem gram_scales (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let x := cutoffCoordinate
    let B := w.factors.precision q
    let c := w.factors.price q
    let W := columnWeight s c.horizon
    Γ ⊢[PRAAx] le one (denominator s x t B) ⋏ le one W := by
  intro s t x B c W
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have hd := (exact_scale s x t B src.andE₁ src.andE₂ high (Common.one_le_succ _)).andE₁
  have six := modulus_six (Γ := Γ) q
  have count := (cofinal_count_bounds s x t high src.andE₁.andE₁ six).andE₁
  have hw : Γ ⊢[PRAAx] le one W :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two count) (factorial_positive c.horizon)
  exact .andI hd hw

theorem gram_of_estimate (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (h : Γ ⊢[PRAAx] w.gramEstimate q a) :
    Γ ⊢[PRAAx] w.factors.gramBound q := by
  let F := w.factors
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  let B := F.precision q
  let D := denominator s x t B
  let c := F.price q
  let W := columnWeight s c.horizon
  let N := columnNumerator s t B (fieldDiscriminant s) c.mesh c.horizon
  let C := columnLimit s t B (fieldDiscriminant s) c.mesh c.horizon
  let H := columnArch s t B w.rank C (ZT.ofNat zero) (ZT.ofNat zero)
  ipra_rcases gram_scales w q guard as ⟨hd,hw⟩
  have cap := rounded w.degree w.dimension w.rank (D*pw x (num 99)) W a N (auxiliary s t B) hw h.andE₂
  exact powered_gram H D w.dimension w.rank (nearRank x) w.degree w.gram hd
    (under_weaken hd h.andE₁ cap)

#print axioms gram_scales
#print axioms gram_of_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
