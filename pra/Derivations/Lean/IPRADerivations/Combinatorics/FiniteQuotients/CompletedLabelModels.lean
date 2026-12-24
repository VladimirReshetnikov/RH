import IPRADerivations.Combinatorics.FiniteQuotients.CompletedLabels
import IPRADerivations.Foundations.GeneratedModels.BoundedConnectives

/-! # Surjectivity from the labels named at a point of a PRA model -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.TranslationLabels

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_test_iff)

variable {M : PRAModel} {x : M.V} (f : PTm 2) {N R y : PTm 1}

/-- A missing label would have a named counterexample by bounded search. -/
theorem onto_of_named
    (h : ∀ i : PTm 1, lt i R ∈ theory M x → hasLabel f N y i ∈ theory M x) :
    onto f N R y ∈ theory M x := by
  unfold onto
  refine (bounded_test_iff M x _ ?_ R).mpr ?_
  · unfold hasLabel
    exact .ex (Syn.shift N) (.qf trivial)
  simp only [subst_hasLabel,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact h

#print axioms onto_of_named

end LeanProofs.IPRA.Combinatorics.TranslationLabels
