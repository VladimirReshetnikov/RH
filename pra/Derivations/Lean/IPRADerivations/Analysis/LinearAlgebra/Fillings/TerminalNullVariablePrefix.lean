import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalNullVariableSplit
import IPRADerivations.Core.SumTactics

/-! Read the label and radix bounds needed at each prefix of the filling. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange subst_columnLabelRange)
open TerminalFillingTraceLabelCounts (traceHeightSum forwardHeightBody full_trace_height_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_labels (F r N i : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F r N) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] columnsLabelRange F i N := by
  unfold columnsLabelRange
  ipra_enter [hj] with [hi,labels] using [subst_columnsLabelRange,subst_columnLabelRange]
  ipra_elim labels at (var 0) with [lt_of_lt_of_le hj (le_of_lt hi)] using [columnsLabelRange]

theorem prefix_room (F r T i : PTm n)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F r r) T) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] le (traceHeightSum F i i + sndT (entry F i)) T := by
  have total := le_congr (full_trace_height_sum F r) (.eqRefl _) radix
  have hp := le_congr (.eqRefl _) (SumTactics.sum_split_of_le forwardHeightBody (x := F) hi).eqSymm
    (le_add_right _ _)
  have step := sum_succ' (Γ := Γ) forwardHeightBody i F
  simp only [forwardHeightBody,inst2,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] at step
  exact le_congr (step.eqTrans (congrAdd (full_trace_height_sum F i).eqSymm (.eqRefl _)))
    (.eqRefl _) (le_trans hp total)

#print axioms prefix_labels
#print axioms prefix_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
