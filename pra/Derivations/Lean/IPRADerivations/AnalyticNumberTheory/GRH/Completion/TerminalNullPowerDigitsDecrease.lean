import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerDigitsLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerFactorDegree

/-! The digit change after removing one variable is exactly the decrease used by the multinomial recursion. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange substitutedExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lower_decrease (b j N v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j (pw b N))
    (hv : Γ ⊢[PRAAx] lt v N) (pos : Γ ⊢[PRAAx] le one (entry (degreeCounts b j N) v)) :
    Γ ⊢[PRAAx] decreaseAt (degreeCounts b j N) (degreeCounts b (monus j (pw b v)) N) N v := by
  unfold decreaseAt
  ipra_enter [ht] with [hb,hj,hv,pos] using [subst_entry,subst_degreeCounts,subst_eqb]
  exact lower_digit _ _ _ _ _ hb hj hv pos ht

#print axioms lower_decrease

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
