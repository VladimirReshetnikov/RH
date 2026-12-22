import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullStageTotals
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDirectedCredits

/-! # Split the constant part of each directed fee -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stage_height_split (A W m B H Q : PTm n) :
    Γ ⊢[PRAAx] stageHeight A W m B H Q ≐ boxTotal A W m H Q + columnTotal W B Q := by
  unfold stageHeight boxTotal columnTotal
  ipra_sum_lin on Q [_hs] using [subst_heightParams]
  exact (stage_height_at _ _ _ _ _ _).eqTrans
    (congrAdd (box_row_at _ _ _ _ _).eqSymm (column_row_at _ _ _).eqSymm)

#print axioms stage_height_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
