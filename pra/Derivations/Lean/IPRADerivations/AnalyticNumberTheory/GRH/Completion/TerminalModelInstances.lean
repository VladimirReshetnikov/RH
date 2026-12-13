import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelNumerals

/-! At a generator every quantifier ranges over term values. The equivalences apply to arbitrary formulas and bounds are unnecessary. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

private theorem instance_at (φ : Fm PTm 2) (t : PTm 1) :
    φ.subst (Syn.inst t) ∈ theory M x ↔ M.tm.Holds φ (Fin.cases (M.tm.eval t ![x]) ![x]) := by
  change M.tm.Holds (φ.subst (Syn.inst t)) ![x] ↔ _
  rw [M.tm.holds_subst]
  have eq : (fun j => M.tm.eval (Syn.inst t j) ![x]) = Fin.cases (M.tm.eval t ![x]) ![x] := by
    funext j
    cases j using Fin.cases
    · rfl
    · simp [M.tm.eval_var]
  rw [eq]

theorem all_iff (g : Generated M x) (φ : Fm PTm 2) :
    Fm.all φ ∈ theory M x ↔ ∀ t : PTm 1, φ.subst (Syn.inst t) ∈ theory M x := by
  constructor
  · exact fun h t => (instance_at _ _).mpr (h _)
  · intro h y
    obtain ⟨t,rfl⟩ := g y
    exact (instance_at φ t).mp (h t)

theorem ex_iff (g : Generated M x) (φ : Fm PTm 2) :
    Fm.ex φ ∈ theory M x ↔ ∃ t : PTm 1, φ.subst (Syn.inst t) ∈ theory M x := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨t,rfl⟩ := g y
    exact ⟨t,(instance_at φ t).mpr h⟩
  · rintro ⟨t,h⟩
    exact ⟨_,(instance_at φ t).mp h⟩

#print axioms all_iff
#print axioms ex_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances
