import IPRADerivations.Core.Descent
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections
import IPRADerivations.Foundations.GeneratedModels.FirstCoverCode

/-! # Bounding the number of first covers by separating labels

Labels are read only on retained rows. Equal labels force coverage
in both directions, which suffices for equality of the row indices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)

private def entryLabel (R : PTm 3) (N y : PTm 1) (F : PTm 2) (z : PTm 1) : PTm 2 :=
  let a := entry R (inst1 N (var 1)) (inst1 y (var 1)) (var 0)
  inst2 F a (inst1 z (var 1))

private theorem entryLabel_at (R : PTm 3) (N y : PTm 1) (F : PTm 2) (z i : PTm 1) :
    inst2 (entryLabel R N y F z) i (var 0) = inst2 F (entry R N y i) z := by
  change Syn.subst ![i,var 0] (entryLabel R N y F z) = _
  simp only [entryLabel,subst_inst2,subst_entry,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {M : PRAModel} {x : M.V} {R : PTm 3} {N y K : PTm 1}

theorem length_le_of_labels (F : PTm 2) (z : PTm 1)
    (range : ∀ i, lt i N ∈ theory M x → Matches M x R y i i →
      lt (inst2 F i z) K ∈ theory M x)
    (same : ∀ i j, lt i N ∈ theory M x → lt j N ∈ theory M x →
      Matches M x R y i i → Matches M x R y j j →
      (inst2 F i z ≐ inst2 F j z) ∈ theory M x → Matches M x R y i j) :
    le (length R N y) K ∈ theory M x := by
  refine injection_le (entryLabel R N y F z) (var 0) ?_ ?_
  · intro i hi
    rw [entryLabel_at]
    exact range _ (entry_spec hi).1 (entry_spec hi).2.1
  intro i j hi hj eq
  rw [entryLabel_at,entryLabel_at] at eq
  obtain ⟨bi,si,_⟩ := entry_spec hi
  obtain ⟨bj,sj,_⟩ := entry_spec hj
  exact entry_unique hi hj (same _ _ bi bj si sj eq)
    (same _ _ bj bi sj si (ipra_fact [eq] => eq.eqSymm))

#print axioms length_le_of_labels

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
