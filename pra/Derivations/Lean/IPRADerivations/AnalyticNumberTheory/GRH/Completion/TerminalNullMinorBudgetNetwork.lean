import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetHeight

/-! Compare the original list of determinant orders with the
computed network budget. The layout discharges every height bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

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
open TerminalRateAccount (prepend item)
open MinorSource (records)
open MinorSite (count)
open MinorAxis (setup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem bounded_layout (Q b S V r N : PTm n) (layout : Γ ⊢[PRAAx] slotLayout Q b S V r)
    (hb : Γ ⊢[PRAAx] le b N) : Γ ⊢[PRAAx] bounded V r N := by
  unfold bounded
  ipra_enter [hj] with [layout,hb] using [subst_slotLayout]
  exact lt_of_lt_of_le (MinorSource.safe_at _ _ _ _ _ _ zero layout hj).andE₂.andE₁ hb

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def rates (D I t : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ s : PTm 1, lt s a.Q ∈ Ω → ∀ h : PTm 1, lt h a.N ∈ Ω →
    le (pw a.p a.J * D * entry (entry t s) h) (I * frame a s h) ∈ Ω

def fitsCounts (V : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ s : PTm 1, lt s a.Q ∈ Ω → ∀ h : PTm 1, lt h a.N ∈ Ω →
    le (multiplicity (entry V s) (count a.records s) h) (entry (entry a.counts s) h) ∈ Ω

theorem determinant_bound (g : Generated M x) (E V G C m b D I t : PTm 1)
    (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V G C m a.Q b) a.records a.Q ∈ theory M x)
    (rate : rates a D I t (theory M x)) (num : fitsCounts a V (theory M x)) :
    le (pw a.p a.J * D * detCost a t V) (I * a.cost) ∈ theory M x := by
  unfold detCost total FamilyNetwork.cost networkCosts
  refine sum_le_model g (siteBody detBody) (oB networkMatrix) (pw a.p a.J * D) I a.Q
    (pairT a.records (pairT t V)) (pairT a.N (net a)) ?_
  intro s hs
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend shape (prepend hs (prepend hb nil))
  have size := close (maximal M x) use (bounded_layout _ _ _ _ _ a.N
    (records_layout a.records E V G C m a.Q b s (item use 0) (item use 1)) (item use 2))
  have bill := charge_site a g (pw a.p a.J * D) I s (entry t s) (entry V s) (count a.records s)
    size (rate s hs) (num s hs)
  have ctx := prepend bill nil
  exact close (maximal M x) ctx (le_congr
    (congrMul (.eqRefl _) (site_at detBody a.records t V s).eqSymm) (.eqRefl _) (item ctx 0))

#print axioms bounded_layout
#print axioms determinant_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
