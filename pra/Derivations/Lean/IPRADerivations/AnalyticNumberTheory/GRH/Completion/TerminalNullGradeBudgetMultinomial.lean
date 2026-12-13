import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetOuter

/-! The complete mixed budget. Index records give the source site,
partner direction and common row as in the pure case. A table of
exponents replaces the single source direction. -/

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

variable {M : PRAModel} {v : M.V} (a : FamilyNetwork 1)

def mixedTerms (D I F T X : PTm 1) : PTm 2 :=
  let w := entry (Syn.shift T) (var 0)
  let u := entry (Syn.shift F) (var 0)
  let s := dirSite w
  let t := entry (entry (Syn.shift a.forward) u) s
  outerGrade (Syn.shift a.p) (Syn.shift a.degree) (Syn.shift a.S) (Syn.shift a.m)
    (Syn.shift a.J) (Syn.shift a.N) (Syn.shift a.directions) (Syn.shift a.marks)
    (Syn.shift a.counts) (Syn.shift a.forward) (Syn.shift a.inverse) (Syn.shift a.edges)
    (Syn.shift a.r) s t (succ (partnerHeight w)) (entry (Syn.shift X) (var 0))
    (partnerIndex w) (dirRow w) (Syn.shift D) (Syn.shift I)

def mixedSlots (b F T X : PTm 1) : PTm 2 :=
  let w := entry (Syn.shift T) (var 0)
  let u := entry (Syn.shift F) (var 0)
  let s := dirSite w
  let t := entry (entry (Syn.shift a.forward) u) s
  mixed (Syn.shift a.Q) (Syn.shift b) s t (dirRow w) (entry (Syn.shift X) (var 0))
    (Syn.shift a.N) (partnerHeight w) (partnerIndex w)

theorem terms_at (D I F T X j : PTm 1) :
    let w := entry T j
    inst2 (mixedTerms a D I F T X) j (var 0) =
      mixedGrade a D I (dirSite w) (entry F j) (entry X j) (partnerHeight w) (partnerIndex w)
        (dirRow w) := by
  simp only [mixedTerms,inst2,subst_outerGrade,subst_entry,subst_dirSite,subst_partnerHeight,
    subst_partnerIndex,subst_dirRow,PTm.subst_succ,sample_read_shift,Syn.subst_var,Matrix.cons_val_zero]
  rfl

theorem slots_at (b F T X j : PTm 1) :
    let w := entry T j
    inst2 (mixedSlots a b F T X) j (var 0) =
      mixedUsage a b (dirSite w) (entry F j) (entry X j) (partnerHeight w) (partnerIndex w)
        (dirRow w) := by
  simp only [mixedSlots,inst2,subst_mixed,subst_entry,subst_dirSite,subst_partnerHeight,
    subst_partnerIndex,subst_dirRow,sample_read_shift,Syn.subst_var,Matrix.cons_val_zero]
  rfl

theorem mixed_budget (gen : Generated M v) (D I F T X k E V G C m b e w : PTm 1)
    (hb : le b a.N ∈ theory M v)
    (shape : setup (records a.records E V G C m a.Q b) a.records a.Q ∈ theory M v)
    (support : live (records a.records E V G C m a.Q b) a.records a.Q b e ∈ theory M v)
    (num : enough (histogram a V) a.counts a.Q a.N ∈ theory M v)
    (hw : le (filling a (charges a b) V) w ∈ theory M v)
    (perm : a.permutation ∈ theory M v) (hf : labelRange F k a.r ∈ theory M v)
    (cells : ∀ j : PTm 1, lt j k ∈ theory M v →
      let z := entry T j
      lt (dirSite z) a.Q ∈ theory M v ∧ lt (succ (partnerHeight z)) b ∈ theory M v ∧
      lt (partnerIndex z) (succ (partnerHeight z)) ∈ theory M v ∧ lt (dirRow z) b ∈ theory M v ∧
      placed b (entry X j) a.N (theory M v))
    (used : inside (ledger (mixedSlots a b F T X) (slotCount a.Q b) (var 0) k) (degreeCounts
        (succ (degree (records a.records E V G C m a.Q b) a.records a.Q)) e (slotCount a.Q b))
      (slotCount a.Q b) ∈ theory M v) :
    le (ap2 (sumF (mixedTerms a D I F T X)) k (var 0))
      (I * a.cost + (pw a.p a.J * D) * w) ∈ theory M v := by
  refine ledger_budget_in_model a gen (mixedSlots a b F T X) _ (var 0) _ _ E V G C m b
    (charges a b) D I e w hb shape support num hw ?_ used
  intro j hj
  obtain ⟨hs,hg,hk,hi,active⟩ := cells j hj
  have z := prepend hf (prepend hj (by simp [Uses] : Uses (theory M v) []))
  have hu := close (maximal M v) z (label_at _ _ _ _ (ctx z 0) (ctx z 1))
  rw [terms_at,slots_at]
  exact mixed_bound a gen b D I _ _ _ _ _ _ hb perm hs hu hg hk hi active

#print axioms terms_at
#print axioms slots_at
#print axioms mixed_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
