import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleShape

/-! Read both the price and the slot multiplicities of a chosenCell cell
from the same network index table. Rows and offsets can repeat. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chosenCell (X R Z i : PTm n) := tableItem X (entry R i) (entry Z i)
ipra_subst chosenCell

def takeGrade (X R Z : PTm 1) : PTm 2 :=
  chosenCell (Syn.shift X) (Syn.shift R) (Syn.shift Z) (var 0)

theorem take_grade (X R Z i : PTm 1) :
    inst2 (takeGrade X R Z) i (var 0) = chosenCell X R Z i := by
  simp only [takeGrade,inst2,subst_chosenCell,sample_read_shift,Syn.subst_var,Matrix.cons_val_zero]

def draw (p E A Q b u w : PTm n) :=
  usage (slotCount Q b) (atom (pw p (entry E u))
    (index b (dirSite w) (dirHeight w) (dirIndex w) (dirRow w))
    (index b (entry (entry A u) (dirSite w)) (partnerHeight w) (partnerIndex w) (dirRow w)))
ipra_subst draw [subst_slotCount]

variable (a : FamilyNetwork 1)

def takeSlots (b F T R Z : PTm 1) : PTm 2 :=
  draw (Syn.shift a.p) (Syn.shift a.edges) (Syn.shift a.forward) (Syn.shift a.Q)
    (Syn.shift b) (entry (Syn.shift F) (entry (Syn.shift R) (var 0)))
    (chosenCell (Syn.shift T) (Syn.shift R) (Syn.shift Z) (var 0))

theorem take_slots (b F T R Z i : PTm 1) :
    inst2 (takeSlots a b F T R Z) i (var 0) =
      usage (slotCount a.Q b) (item a b (entry F (entry R i)) (chosenCell T R Z i)) := by
  simp only [takeSlots,inst2,subst_draw,subst_entry,subst_chosenCell,sample_read_shift,
    Syn.subst_var,Matrix.cons_val_zero]
  rfl

theorem grid_bound {Δ : List (Fm PTm 1)} (b D I F T m N R Z i : PTm 1)
    (hb : Δ ⊢[PRAAx] le b a.N) (perm : Δ ⊢[PRAAx] a.permutation)
    (hr : Δ ⊢[PRAAx] lt (entry R i) m) (hz : Δ ⊢[PRAAx] lt (entry Z i) (succ N))
    (hu : Δ ⊢[PRAAx] lt (entry F (entry R i)) a.r)
    (hw : Δ ⊢[PRAAx] indicesAdmissible a.Q a.N a.degree (chosenCell T R Z i))
    (fit : Δ ⊢[PRAAx] fits b (chosenCell T R Z i)) :
    Δ ⊢[PRAAx] le (inst2 (takeGrade (a.gradeGrid D I F T m N) R Z) i (var 0))
      (TerminalJetChain.charge (common a b D I) (inst2 (takeSlots a b F T R Z) i (var 0))
        (slotCount a.Q b)) := by
  rw [take_grade,take_slots]
  have h := item_bound a b D I _ _ hb perm hu hw fit
  exact le_congr (a.grade_grid_at D I F T m N _ _ hr hz).eqSymm
    (charge_usage _ _ _ h.andE₁).eqSymm h.andE₂

#print axioms take_grade
#print axioms take_slots
#print axioms grid_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
