import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryNormFactors

/-! # Reuse the determinant price mesh for the prime sum

The horizon for the determinant covers the selected prime and every
smaller index. Retain the full archimedean demand for the diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchActualPrice (horizonDemand meshFloor)

variable {Γ : List (Fm PTm 1)}

theorem TerminalRateSchedule.price_window (s : Inputs) (x t B P I A N extra : PTm 1)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let c := TerminalRateSchedule.price s x t B P I A (N+extra)
    Γ ⊢[PRAAx] le one c.mesh ⋏ le (x*cofinalBase s x t) c.mesh ⋏
      le (c.mesh*N) c.horizon ⋏ le (meshFloor s x t) c.mesh ⋏
      le (c.mesh*horizonDemand s x t I) c.horizon := by
  intro c
  have h := TerminalGainArchSharedClock.paid s x t I (succ A) (N+extra) src.andE₁ src.andE₂ high
  exact .andI (le_trans (Common.one_le_succ A) h.andE₂.andE₂.andE₁)
    (.andI (le_trans (le_add_right _ _) h.andE₁)
      (.andI (le_trans (mul_le_mul_left c.mesh (le_add_right _ _)) h.andE₂.andE₂.andE₂)
        (.andI h.andE₁ h.andE₂.andE₁)))

namespace OrdinaryInvolutionBounded

theorem NormFactors.price_window (w : NormFactors) (q : Request)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let z := principalData q q.tailOrder one
    let c := w.price q
    Γ ⊢[PRAAx] le one c.mesh ⋏ le (cutoffCoordinate*z.base) c.mesh ⋏
      le (c.mesh*succ z.exceptionPrime) c.horizon ⋏
      le (meshFloor s cutoffCoordinate t) c.mesh ⋏
      le (c.mesh*horizonDemand s cutoffCoordinate t (fieldDiscriminant s)) c.horizon := by
  intro s t z c
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  exact TerminalRateSchedule.price_window s cutoffCoordinate t (w.precision q) z.exceptionPrime
    (fieldDiscriminant s) _ (succ z.exceptionPrime) _ src high

#print axioms TerminalRateSchedule.price_window
#print axioms NormFactors.price_window

end OrdinaryInvolutionBounded
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
