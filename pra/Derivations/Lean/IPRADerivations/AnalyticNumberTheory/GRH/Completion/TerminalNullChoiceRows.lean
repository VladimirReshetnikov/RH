import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceFirstMark

/-! The row profile counts boxes labelled v across all columns of a height
and then across all heights. These counts control changes of markedTotal. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalNullFrame (weightBody)
open LeanProofs.IPRA.Pigeonhole (noRep subst_noRep)
open LeanProofs.IPRA.Pigeonhole (cnt cnt_succ)
open TerminalNullFrame (weight_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowHeightBody : PTm 2 :=
  let z := var 1
  cnt weightBody (sndT (sndT z)) (fstT z) (entry (fstT (sndT z)) (var 0))

def rowHeight (v F h κ : PTm n) :=
  ap2 (sumF rowHeightBody) κ (pairT v (pairT F h))

ipra_subst rowHeight

theorem row_height_at (v F h i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowHeightBody i (pairT v (pairT F h)) ≐
      cnt weightBody h v (entry F i) := by
  ipra_eval [rowHeightBody,cnt]

theorem marked_height_zero (F J h κ : PTm n) :
    Γ ⊢[PRAAx] markedHeight F J zero h κ ≐ zero := by
  unfold markedHeight
  ipra_sum_zero [_hi]
  ipra_rw [marked_height_at,marked_rows_zero]

theorem marked_height_succ (F J r h κ : PTm n) :
    Γ ⊢[PRAAx] markedHeight F J (succ r) h κ ≐
      markedHeight F J r h κ+firstMark J r*rowHeight (entry J r) F h κ := by
  unfold markedHeight rowHeight
  ipra_sum_lin on κ [_hi] using [subst_firstMark]
  ipra_rw [marked_height_at,marked_height_at,row_height_at,marked_rows_succ]

def rowTotalBody : PTm 2 :=
  let z := var 1
  let h := var 0
  rowHeight (fstT z) (entry (fstT (sndT z)) h) h (entry (sndT (sndT z)) h)

def rowTotal (v F K N : PTm n) :=
  ap2 (sumF rowTotalBody) N (pairT v (pairT F K))

ipra_subst rowTotal

theorem row_total_at (v F K h : PTm n) :
    Γ ⊢[PRAAx] inst2 rowTotalBody h (pairT v (pairT F K)) ≐
      rowHeight v (entry F h) h (entry K h) := by
  ipra_eval [rowTotalBody]

theorem marked_total_zero (F J K N : PTm n) :
    Γ ⊢[PRAAx] markedTotal F J zero K N ≐ zero := by
  unfold markedTotal
  ipra_sum_zero [_hi]
  ipra_rw [marked_total_at,marked_height_zero]

theorem marked_total_succ (F J r K N : PTm n) :
    Γ ⊢[PRAAx] markedTotal F J (succ r) K N ≐
      markedTotal F J r K N+firstMark J r*rowTotal (entry J r) F K N := by
  unfold markedTotal rowTotal
  ipra_sum_lin on N [_hi] using [subst_firstMark]
  ipra_rw [marked_total_at,marked_total_at,row_total_at,marked_height_succ]

#print axioms row_height_at
#print axioms marked_height_zero
#print axioms marked_height_succ
#print axioms row_total_at
#print axioms marked_total_zero
#print axioms marked_total_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
