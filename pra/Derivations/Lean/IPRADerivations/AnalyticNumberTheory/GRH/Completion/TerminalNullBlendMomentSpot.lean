import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleData
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! A single check of the network directions covers all smaller coefficient indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slot_digits_mono (p i k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] le (slotDigits p i) (slotDigits p k) := by
  refine .orE (lt_or_le (slotDigits p k) (slotDigits p i)) ?_ Prf.hyp0
  exact le_lt_absurd _ (le_trans (slot_earlier p i _ Prf.hyp0) h.wk) (slot_small p k hp.wk)

theorem spot_mono (p N A E J m i k b z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] le i k)
    (spot : Γ ⊢[PRAAx] seriesSpot p N A E J m i b z) :
    Γ ⊢[PRAAx] seriesSpot p N A E J m k b z :=
  .andI spot.andE₁ (.andI spot.andE₂.andE₁ (.andI
    (lt_of_lt_of_le spot.andE₂.andE₂.andE₁ (slot_digits_mono p i k hp h))
    spot.andE₂.andE₂.andE₂))

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem spot_mono_at {p N A E J m i k b z : PTm 1}
    (hp : prime p ∈ theory M x) (h : le i k ∈ theory M x)
    (spot : seriesSpot p N A E J m i b z ∈ theory M x) :
    seriesSpot p N A E J m k b z ∈ theory M x :=
  of_derivation (ipra_uses [hp, h, spot])
    (spot_mono _ _ _ _ _ _ _ _ _ _ Prf.hyp0 Prf.hyp1 Prf.hyp2)

theorem sample_mono (D I P W N X c F J B m i k T C : PTm 1)
    (hp : prime a.p ∈ theory M x) (h : le i k ∈ theory M x)
    (data : a.networkSampleData (theory M x) D I P W N X c F J B m k T C) :
    a.networkSampleData (theory M x) D I P W N X c F J B m i T C := by
  obtain ⟨hx,h0,hb,hw,dirs⟩ := data
  exact ⟨hx, h0, hb, hw, fun b z spot => dirs b z (spot_mono_at hp h spot)⟩

#print axioms slot_digits_mono
#print axioms spot_mono
#print axioms spot_mono_at
#print axioms sample_mono

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
