import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitLoss
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySharedClock
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.DyadicLogLower
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicDyadic

/-! # Quantitative level credit at the ordinary query

The selected prime is at least the base raised to the lift count.
Its logarithm contributes at least one base logarithm per lift.
The exceptional row supplies a second factor of the lift count.
Their product covers the near cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 54500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.DyadicLogLower (log_lower)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonic_log_numerator_mono
  harmonic_log_numerator_pow_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeModelGuard (totient_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds)
open PrimeRemainderCofinalPlaces (fixed_scale_separation totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainArchActualPrice (horizonDemand meshFloor)
open TerminalGainWeight (column)
open TerminalRateSelected (far_le_base selected_power)

variable {Γ : List (Fm PTm 1)} (q : Request) (B : PTm 1)

theorem unit_level_power_credit (M L : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hM : Γ ⊢[PRAAx] le one M)
    (clock : Γ ⊢[PRAAx] le (M*(principalData q q.tailOrder B).exceptionPrime) L) :
    let x := cutoffCoordinate
    let z := principalData q q.tailOrder B
    let A := logNum M (fact L) z.base
    Γ ⊢[PRAAx] le (num 16*fact L) A ⋏
      le (num 4*(x*z.base)*z.placeCount*A) (unitLevelCredit z M L) := by
  intro x z A
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let D := fieldDiscriminant s
  let m := z.lifts
  let P := z.exceptionPrime
  let F := fact L
  let p := logNum M F P
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have large := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have bound := (field_of_supply q q.tailOrder hN).impI.ofNil.impE guard
  have chosen := selected_power s x t B D src.andE₁ src.andE₂ guard.andE₂.andE₂
    (selected_query q hN).andE₂.andE₁.ofNil guard.andE₂.andE₁ bound.andE₁ bound.andE₂.andE₁
  have cut := cofinal_cutoff_bounds s x t src.andE₁ src.andE₂ large
  have wide : Γ ⊢[PRAAx] le (pw two (num 34)) z.far :=
    le_trans (pw_le_pw_exp Common.one_le_two
      (le_trans (le_trans (by ipra_le!) cut.andE₁) (le_base_pw Common.one_le_two)))
      cut.andE₂.andE₂.andE₂.andE₁
  have base : Γ ⊢[PRAAx] le (pw two (num 34)) z.base :=
    le_trans wide (far_le_base s x t src.andE₁ src.andE₂ large)
  have low : Γ ⊢[PRAAx] le (pw z.base m) P := chosen.andE₂
  have paid := le_trans (mul_le_mul_left M low) clock
  have hm : Γ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have hb := le_trans (pw_one_le Common.one_le_two _) base
  have log : Γ ⊢[PRAAx] le (m*A) p :=
    le_trans (harmonic_log_numerator_pow_bounds hM hb paid).andE₁
      (harmonic_log_numerator_mono (M := M) (F := F) low)
  have hx := (fixed_scale_separation s x t one src.andE₁ src.andE₂ large (le_refl _)).andE₁
  have sq : Γ ⊢[PRAAx] le x (m*m) := (admissible_rank_bounds x hx).andE₁
  refine .andI (log_lower M F z.base hM base ?_) ?_
  · exact le_trans (mul_le_mul_left M (le_base_pw hm)) (le_trans paid (PsiModulus.le_fact L))
  · change Γ ⊢[PRAAx] le (num 4*(x*z.base)*z.placeCount*A) (num 4*m*z.placeCount*z.base*p)
    ipra_le 𝔞 (num 4*m*z.placeCount*z.base)*sl log + 𝔞 (num 4*z.base*z.placeCount*A)*sl sq

theorem unit_level_credit (M L : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hM : Γ ⊢[PRAAx] le one M)
    (clock : Γ ⊢[PRAAx] le (M*(principalData q q.tailOrder B).exceptionPrime) L) :
    let x := cutoffCoordinate
    let z := principalData q q.tailOrder B
    Γ ⊢[PRAAx] le (num 64*(x*z.base)*totalPlaceCount x*fact L) (unitLevelCredit z M L) := by
  intro x z
  let c := totalPlaceCount x
  let f := phi q.movingInputs.leftModulus
  let A := logNum M (fact L) z.base
  have h := unit_level_power_credit q B M L hN guard hM clock
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have hf : Γ ⊢[PRAAx] le one f := totient_positive _ src.andE₁.andE₁
  refine le_trans ?_ h.andE₂
  change Γ ⊢[PRAAx] le (num 64*(x*z.base)*c*fact L) (num 4*(x*z.base)*(c*f)*A)
  ipra_le 𝔞 (num 4*x*z.base*c)*(𝔞 A*sl hf + sl h.andE₁)

theorem unit_price_window (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let z := principalData q q.tailOrder B
    let c := unitPrice q B
    Γ ⊢[PRAAx] le one c.mesh ⋏ le (cutoffCoordinate*z.base) c.mesh ⋏
      le (c.mesh*succ z.exceptionPrime) c.horizon ⋏
      le (meshFloor s cutoffCoordinate t) c.mesh ⋏
      le (c.mesh*horizonDemand s cutoffCoordinate t (fieldDiscriminant s)) c.horizon := by
  intro s t z c
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have large := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  exact TerminalRateSchedule.price_window s cutoffCoordinate t B z.exceptionPrime
    (fieldDiscriminant s) _ (succ z.exceptionPrime) _ src large

theorem unit_loss_at_price
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let x := cutoffCoordinate
    let z := principalData q q.tailOrder B
    let H := z.baseLogDen*z.baseLogDen
    let c := unitPrice q B
    Γ ⊢[PRAAx] le (fact z.far*H*(num 64*(x*z.base)*totalPlaceCount x*fact c.horizon))
      (unitLoss z (column c.mesh c.horizon) (unitRange q B)) := by
  intro x z H c
  have win := unit_price_window q B guard
  have clock := le_trans (mul_le_mul_left c.mesh (le_succ_self z.exceptionPrime))
    win.andE₂.andE₂.andE₁
  exact le_trans (mul_le_mul_left _ (unit_level_credit q B c.mesh c.horizon hN guard win.andE₁ clock))
    (unit_loss_level q B c.mesh c.horizon hN guard)

#print axioms unit_level_power_credit
#print axioms unit_level_credit
#print axioms unit_price_window
#print axioms unit_loss_at_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
