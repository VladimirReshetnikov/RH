import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleData

/-! A single check of the network directions covers all smaller coefficient indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open private least_exponent_le from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slot_digits_mono (p i k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] le (slotDigits p i) (slotDigits p k) :=
  least_exponent_le _ _ _ (lt_of_le_of_lt h (slot_small p k hp))

theorem spot_mono (p N A E J m i k b z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] le i k)
    (spot : Γ ⊢[PRAAx] seriesSpot p N A E J m i b z) :
    Γ ⊢[PRAAx] seriesSpot p N A E J m k b z :=
  .andI spot.andE₁ (.andI spot.andE₂.andE₁ (.andI
    (lt_of_lt_of_le spot.andE₂.andE₂.andE₁ (slot_digits_mono p i k hp h))
    spot.andE₂.andE₂.andE₂))

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem sample_mono (D I P W N X c F J B m i k T C : PTm 1)
    (hp : prime a.p ∈ theory M x) (h : le i k ∈ theory M x)
    (data : a.networkSampleData (theory M x) D I P W N X c F J B m k T C) :
    a.networkSampleData (theory M x) D I P W N X c F J B m i T C := by
  obtain ⟨hx,h0,hb,hw,dirs⟩ := data
  refine ⟨hx,h0,hb,hw,?_⟩
  intro b z spot
  have ctx := prepend hp (prepend h (prepend spot (by simp [Uses] : Uses (theory M x) [])))
  exact dirs b z (close (maximal M x) ctx (spot_mono _ _ _ _ _ _ _ _ _ _
    (item ctx 0) (item ctx 1) (item ctx 2)))

#print axioms slot_digits_mono
#print axioms spot_mono
#print axioms sample_mono

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
