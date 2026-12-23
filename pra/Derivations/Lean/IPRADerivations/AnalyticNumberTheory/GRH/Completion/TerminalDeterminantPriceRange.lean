import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalNet

/-! # The principal mesh covers the extended prime range

The extra part of the range may depend on the normalized product.
The shared mesh bound is uniform in the archimedean demand. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchSharedClock (meshAt horizonAt)
open TerminalGainCofinalSource (data)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)}

private theorem range_of_demand (s : Inputs) (x t I A N : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le one (meshAt s x t (succ A)) ⋏
      le (meshAt s x t (succ A)*N) (horizonAt s x t I (succ A) N) := by
  have h := (TerminalGainArchSharedClock.paid s x t I (succ A) N srcF srcG large).andE₂.andE₂
  exact .andI (le_trans (Common.one_le_succ A) h.andE₁) h.andE₂

theorem principal_range (s : Inputs) (t B I A h r : PTm 1) (R : ZB) (extra : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate) :
    let z := data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)
    let c := principalPrice s t B I A h r R extra
    Γ ⊢[PRAAx] le one c.mesh ⋏ le (c.mesh*(count z+extra)) c.horizon := by
  dsimp only [principalPrice,TerminalRateSchedule.price]
  exact range_of_demand s cutoffCoordinate t I _ _ srcF srcG large

#print axioms principal_range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
