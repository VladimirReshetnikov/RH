import IPRADerivations.Foundations.MaximalContexts.Model

/-! At a generator every quantifier ranges over term values. The equivalences apply to arbitrary formulas and bounds are unnecessary. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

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

/-- Universal elimination at a named element does not require generation. -/
theorem all_instance {φ : Fm PTm 2} (h : Fm.all φ ∈ theory M x) (t : PTm 1) :
    φ.subst (Syn.inst t) ∈ theory M x :=
  (instance_at φ t).mpr (h _)

theorem all_iff (g : Generated M x) (φ : Fm PTm 2) :
    Fm.all φ ∈ theory M x ↔ ∀ t : PTm 1, φ.subst (Syn.inst t) ∈ theory M x := by
  constructor
  · exact all_instance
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

end LeanProofs.IPRA.Foundations.GeneratedModels
