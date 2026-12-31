import IPRADerivations.Core.Descent
import IPRADerivations.Foundations.MaximalContexts.Model

/-! # Formulas and families of bounds at a projected input

The ambient point and the value of the projection can both be arbitrary
elements of the model. No generation or directedness hypothesis is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

theorem pull (M : PRAModel) (z : M.V) (y : PTm 1) (P : Fm PTm 1) :
    P.subst ![y] ∈ theory M z ↔ P ∈ theory M (M.tm.eval y ![z]) := by
  have e : (fun i => M.tm.eval (![y] i) ![z]) = ![M.tm.eval y ![z]] := by
    funext i
    fin_cases i
    rfl
  have h := M.tm.holds_subst P ![y] ![z]
  rw [e] at h
  exact h

variable {ι : Type}

theorem pull_bounds (M : PRAModel) (z : M.V) (y t : PTm 1) (B : ι → PTm 1) :
    (∀ i, le (inst1 (B i) y) (inst1 t y) ∈ theory M z) ↔
      (∀ i, le (B i) t ∈ theory M (M.tm.eval y ![z])) := by
  refine forall_congr' fun i => ?_
  simpa only [inst1,subst_le] using pull M z y (le (B i) t)

theorem pull_bounds_congr {M : PRAModel} {z : M.V} {y y' : PTm 1}
    (t : PTm 1) (B : ι → PTm 1) (e : (y ≐ y') ∈ theory M z) :
    (∀ i, le (inst1 (B i) y) (inst1 t y) ∈ theory M z) ↔
      (∀ i, le (inst1 (B i) y') (inst1 t y') ∈ theory M z) := by
  have eq : M.tm.eval y ![z] = M.tm.eval y' ![z] := e
  rw [pull_bounds M z y t B,pull_bounds M z y' t B,eq]

#print axioms pull
#print axioms pull_bounds
#print axioms pull_bounds_congr

end LeanProofs.IPRA.Foundations.GeneratedModels
