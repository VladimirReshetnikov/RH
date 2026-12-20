import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetRegroup
import IPRADerivations.Foundations.GeneratedModels.ScaledSums

/-! Sum a local budget without rounding or first dividing by the
common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra

export LeanProofs.IPRA.Foundations.GeneratedModels (sum_le_model)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_sum_le (A B : PTm 2) (L R N y t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift L * inst2 A (var 0) (Syn.shift y)) (Syn.shift R * inst2 B (var 0) (Syn.shift t)))) :
    Γ ⊢[PRAAx] le (L * ap2 (sumF A) N y) (R * ap2 (sumF B) N t) :=
  sum_scaled_le_scaled A B L R N y t h

#print axioms scaled_sum_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
