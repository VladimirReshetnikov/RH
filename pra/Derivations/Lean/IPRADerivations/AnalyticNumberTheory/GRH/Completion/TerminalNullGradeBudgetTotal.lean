import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetGrid

/-! Total price on a selected list of cells of the actual grade grid.
Every edge uses the same table of charges. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend)
local notation "ctx" => TerminalRateAccount.item

open MinorSource (records degree)
open MinorAxis (setup)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem label_at (F m r i : PTm n) (hf : Γ ⊢[PRAAx] labelRange F m r)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] lt (entry F i) r := by
  ipra_elim hf at i with [hi] using [labelRange,subst_entry]

variable {M : PRAModel} {v : M.V} (a : FamilyNetwork 1)

def charges (b : PTm 1) := tariffs a (opposite a) b

theorem grid_budget (gen : Generated M v) (D I F T t N R Z k E V G C m b e w : PTm 1)
    (hb : le b a.N ∈ theory M v)
    (shape : setup (records a.records E V G C m a.Q b) a.records a.Q ∈ theory M v)
    (support : live (records a.records E V G C m a.Q b) a.records a.Q b e ∈ theory M v)
    (num : enough (histogram a V) a.counts a.Q a.N ∈ theory M v)
    (hw : le (filling a (charges a b) V) w ∈ theory M v)
    (perm : a.permutation ∈ theory M v) (hf : labelRange F t a.r ∈ theory M v)
    (cells : ∀ j : PTm 1, lt j k ∈ theory M v →
      lt (entry R j) t ∈ theory M v ∧ lt (entry Z j) (succ N) ∈ theory M v ∧
      indicesAdmissible a.Q a.N a.degree (chosenCell T R Z j) ∈ theory M v ∧
      fits b (chosenCell T R Z j) ∈ theory M v)
    (used : inside (ledger (takeSlots a b F T R Z) (slotCount a.Q b) (var 0) k) (degreeCounts
        (succ (degree (records a.records E V G C m a.Q b) a.records a.Q)) e (slotCount a.Q b))
      (slotCount a.Q b) ∈ theory M v) :
    le (ap2 (sumF (takeGrade (a.gradeGrid D I F T t N) R Z)) k (var 0))
      (I * a.cost + (pw a.p a.J * D) * w) ∈ theory M v := by
  refine ledger_budget_in_model a gen (takeSlots a b F T R Z) _ (var 0) _ _ E V G C m b
    (charges a b) D I e w hb shape support num hw ?_ used
  intro j hj
  obtain ⟨hr,hz,hi,fit⟩ := cells j hj
  have u := prepend hb (prepend perm (prepend hr (prepend hz (prepend hf
    (prepend hi (prepend fit (by simp [Uses] : Uses (theory M v) [])))))))
  exact close (maximal M v) u (grid_bound a b D I F T t N R Z j (ctx u 0) (ctx u 1)
    (ctx u 2) (ctx u 3) (label_at _ _ _ _ (ctx u 4) (ctx u 2)) (ctx u 5) (ctx u 6))

#print axioms label_at
#print axioms grid_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
