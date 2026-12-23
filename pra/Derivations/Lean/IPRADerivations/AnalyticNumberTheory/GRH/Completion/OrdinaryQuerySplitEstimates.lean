import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPairedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeActualRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCofinalMargin

/-! # Separate the volume and prime estimates for the product of lifts

The upper cubic allowance can be computed with the endpoint term
1/B before cubing. The integer comparison prices are still evaluated
at the principal mesh. The source must supply both estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.CubicQuotient (upper)
open FinalLevelPlaceCount (cofinal_count_bounds)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RationalPrimeValuation (nonzero)
open SignedPrimeHeight (total)
open TerminalRateClearing (exact_scale)
open TerminalRateHeckeBudget (arch cofinal_rank_bounds cubic_margin_cofinal cubic_rank_room)
open TerminalRateHeckeBudget.ResidualRows (absolute_of_estimates finiteEstimate realEstimate)

namespace NormPair

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def upperBudget :=
  let F := w.factors
  let B := F.precision q
  let z := principalData q q.tailOrder B
  let S := F.scale q
  upper (S.U*S.F*z.placeCount*cutoffCoordinate*z.base) z.baseLogNum z.baseLogDen B z.lifts z.rank

def volumeTest (a : ZT 1) :=
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  let S := F.scale q
  let W := arch (S.U*S.F) z.placeCount z.lifts z.base
  realEstimate S F.power (w.upperBudget q) (F.jet q) z.rank w.dimension W w.lifts a

def primeTest :=
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  let S := F.scale q
  finiteEstimate S (w.upperBudget q) (F.units q) z.rank w.dimension
    (auxiliaryRank cutoffCoordinate) (total S (F.fees q))

private theorem cover (D e v T P k W : PTm 1)
    (hd : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le one e)
    (hv : Γ ⊢[PRAAx] le one v) (hk : Γ ⊢[PRAAx] le one k)
    (room : Γ ⊢[PRAAx] le (num 384*T*k) W) :
    Γ ⊢[PRAAx] le (num 192*T*P) (D*(e*P)*v*W) := by
  have low : Γ ⊢[PRAAx] le (num 192*T) W := by
    ipra_le sl room + 𝔞 (num 384*T)*sl hk + 𝔞 (num 192*T)
  have pos := Common.one_le_mul _ _ (Common.one_le_mul _ _ hd he) hv
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right P (Common.mul_le_mul pos low))

theorem lift_of_split (a : ZT 1) (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension)
    (hy : Γ ⊢[PRAAx] nonzero w.lifts)
    (real : Γ ⊢[PRAAx] w.volumeTest q a) (finite : Γ ⊢[PRAAx] w.primeTest q) :
    Γ ⊢[PRAAx] w.liftBound q := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let X := cutoffCoordinate
  let F := w.factors
  let B := F.precision q
  let z := principalData q q.tailOrder B
  let S := F.scale q
  let T := S.U*S.F
  let W := arch T z.placeCount z.lifts z.base
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) X :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have hB : Γ ⊢[PRAAx] le (num 72) B := Common.succ_le_succ (le_add_right _ _)
  have hb : Γ ⊢[PRAAx] le one B := Common.one_le_succ _
  have hd := (exact_scale s X t B src.andE₁ src.andE₂ large hb).andE₁
  have six := modulus_six (Γ := Γ) q
  have count := (cofinal_count_bounds s X t large src.andE₁.andE₁ six).andE₁
  have hT : Γ ⊢[PRAAx] le one T :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (factorial_positive z.far)
      (Common.one_le_mul _ _ Common.one_le_two count)) (factorial_positive (F.price q).horizon)
  have hx : Γ ⊢[PRAAx] le two X := le_trans (by ipra_le!) (SpreadPairCofinal.floor_square s X t large)
  have even : Γ ⊢[PRAAx] z.rank ≐ two*quo z.rank two := SpreadPairCofinal.even_rank hx
  have hk := (cofinal_rank_bounds s X t B (fieldPrime s t) src.andE₁ src.andE₂ large hb).andE₁
  have room := cubic_rank_room s X t B (fieldPrime s t) T src.andE₁ src.andE₂ large hb
  have gap := cubic_margin_cofinal s X t B (fieldPrime s t) T (query_right_modulus q)
    src.andE₁ src.andE₂ large hB hT
  exact absolute_of_estimates S F.power (F.beta q) (w.upperBudget q) (F.jet q) (F.units q)
    z.rank w.dimension (auxiliaryRank X) W w.lifts (total S (F.fees q)) a (quo z.rank two)
    hd hy even (cover S.K F.degree w.dimension T F.power z.rank W hd
      (Common.one_le_mul _ _ he (pw_one_le Common.one_le_two _)) hv hk room) gap real finite

#print axioms lift_of_split

end NormPair
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
