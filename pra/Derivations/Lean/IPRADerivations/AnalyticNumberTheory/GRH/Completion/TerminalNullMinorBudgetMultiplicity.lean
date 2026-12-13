import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetPowers

/-! Record the incidence of each actual column with its height.
The resulting matrix lets us regroup determinant prices by height. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplicityBody : PTm 2 :=
  eqb (fstT (var 1)) (sndT (entry (sndT (var 1)) (var 0)))

def multiplicity (V r h : PTm n) := ap2 (sumF multiplicityBody) r (pairT h V)
ipra_subst multiplicity

def priceMatrix : PTm 3 :=
  let h := var 0
  let j := var 1
  let t := fstT (var 2)
  let V := sndT (var 2)
  eqb h (sndT (entry V j)) * entry t h

theorem multiplicity_at (V h j : PTm n) :
    Γ ⊢[PRAAx] inst2 multiplicityBody j (pairT h V) ≐ eqb h (sndT (entry V j)) := by
  ipra_eval [multiplicityBody,subst_entry]

theorem price_row (t V h j : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB priceMatrix) j (pairT h (pairT t V)) ≐
      eqb h (sndT (entry V j)) * entry t h := by
  rw [inst2_rowB]
  ipra_eval [priceMatrix,subst_entry]

theorem price_col (t V h j : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB priceMatrix) h (pairT j (pairT t V)) ≐
      eqb h (sndT (entry V j)) * entry t h := by
  rw [inst2_colB]
  ipra_eval [priceMatrix,subst_entry]

theorem price_height (t V r h : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB priceMatrix) h (pairT r (pairT t V)) ≐
      entry t h * multiplicity V r h := by
  refine (oB_at priceMatrix h r _).eqTrans ?_
  unfold multiplicity
  ipra_sum_lin on r [_hj] using [subst_entry]
  ipra_rw [price_row,multiplicity_at]
  exact mul_comm _ _

#print axioms multiplicity_at
#print axioms price_row
#print axioms price_col
#print axioms price_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
