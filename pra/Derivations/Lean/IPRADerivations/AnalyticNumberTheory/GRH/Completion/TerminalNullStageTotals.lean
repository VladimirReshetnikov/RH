import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.EvalTactics

/-! # Boxes and columns of a stage

Every height-one column contributes to the degree, including those
removed from the fee calculation by a mark. The separate column
total counts only columns of the higher ranks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boxRow : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  entry (fstT a) (var 0) + (fstT b * entry (sndT a) (var 0) + sndT b)

def columnRow : PTm 2 := entry (fstT (var 1)) (var 0) + sndT (var 1)

def boxTotal (A W m H Q : PTm n) :=
  ap2 (sumF boxRow) Q (pairT (pairT A W) (pairT m H))

def columnTotal (W B Q : PTm n) :=
  ap2 (sumF columnRow) Q (pairT W B)

ipra_subst [boxTotal,columnTotal]

theorem box_row_at (A W m H s : PTm n) :
    Γ ⊢[PRAAx] inst2 boxRow s (pairT (pairT A W) (pairT m H)) ≐
      entry A s + (m*entry W s+H) := by
  ipra_eval [boxRow,subst_entry]

theorem column_row_at (W B s : PTm n) :
    Γ ⊢[PRAAx] inst2 columnRow s (pairT W B) ≐ entry W s+B := by
  ipra_eval [columnRow,subst_entry]

#print axioms box_row_at
#print axioms column_row_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
