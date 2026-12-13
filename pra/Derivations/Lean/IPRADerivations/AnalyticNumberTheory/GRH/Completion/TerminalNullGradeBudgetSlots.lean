import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetSurplus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainFillingWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftGrade

/-! The integral numerator of a slot grade on a common denominator.
Only the ordinal enters the frame price. Only the label enters the row charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (slotSite slotHeight slotOrdinal subst_slotSite subst_slotHeight subst_slotOrdinal
  subst_slotRow slot_indices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def price (R W I L s h k b : PTm n) :=
  I * cell (entry R s) h k + L * cell (entry W s) h b
ipra_subst price

def slotPrice (N R W I L i : PTm n) :=
  price R W I L (slotSite N i) (slotHeight N i) (slotOrdinal N i) (MinorSubst.slotRow N i)
ipra_subst slotPrice [MinorSubst.subst_slotRow]

def gradeBody : PTm 2 :=
  let u := sndT (var 1)
  let z := fstT u
  let x := sndT u
  slotPrice (fstT (var 1)) (fstT z) (sndT z) (fstT x) (sndT x) (var 0)

def grades (Q N R W I L : PTm n) :=
  sequence gradeBody (slotCount Q N) (pairT N (pairT (pairT R W) (pairT I L)))
ipra_subst grades

theorem grade_at (Q N R W I L i : PTm n) (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) :
    Γ ⊢[PRAAx] entry (grades Q N R W I L) i ≐ slotPrice N R W I L i := by
  refine (sequence_decode gradeBody hi).eqTrans ?_
  ipra_eval [gradeBody,subst_slotPrice]

theorem grade_slot (Q N R W I L s h k b : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N)
    (hk : Γ ⊢[PRAAx] lt k h) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] entry (grades Q N R W I L) (columnSlot N s h k b) ≐ price R W I L s h k b := by
  refine (grade_at _ _ _ _ _ _ _ (column_slot_lt _ _ _ _ _ _ hs hh hk hb)).eqTrans ?_
  have h := slot_indices N s h k b hh hk hb
  unfold slotPrice
  ipra_rw [h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂.andE₁,h.andE₂.andE₂.andE₂] using [subst_price]

#print axioms grade_at
#print axioms grade_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
