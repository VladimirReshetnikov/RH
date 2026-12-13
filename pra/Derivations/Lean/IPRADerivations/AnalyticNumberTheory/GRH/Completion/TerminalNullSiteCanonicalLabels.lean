import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteUniformLabels

/-! In a generated model, network validity supplies all label guards except the diagram identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem labels_in_model {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (ok : a.valid (theory M x))
    (diagram : ∀ s : PTm 1, lt s a.Q ∈ theory M x → canonical a s ∈ theory M x) :
    labels a.records a.m a.Q ∈ theory M x := by
  rw [labels,all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_labelled,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro s hs
  obtain ⟨valid,rank,_⟩ := ok s hs
  have ctx := prepend (diagram s hs) (prepend valid (prepend rank (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) ctx ((item ctx 0).andI ((item ctx 1).andI (item ctx 2)))

#print axioms labels_in_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
