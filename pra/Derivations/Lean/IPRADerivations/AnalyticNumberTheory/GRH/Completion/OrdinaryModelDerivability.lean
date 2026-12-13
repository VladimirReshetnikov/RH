import IPRADerivations.Foundations.ModelCompleteness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryDerivability

/-! Derivability of ordinary RH in iPRA is truth in every countable model.

`Foundations.ModelCompleteness` proves that a retained sentence which
holds in every countable model of the axioms is derivable, and
`TerminalModelScalar.rh_of_models`, `rh_of_nonstandard_models` apply this
to `RiemannIPRA.RH`. Soundness is the converse. This module states both
directions together, so that the model criteria are seen to ask for
exactly the target and nothing more.

* `retained`: the sentence is in the retained fragment.
* `holds_at`: in a model of the sentence the matrix holds at every element.
* `at_numeral`: under the truth of the sentence in the standard model,
  every numeral instance of the matrix is derivable.
* `derivable_iff_models`: the sentence is derivable exactly when it holds
  in every countable model.
* `derivable_iff_nonstandard`: exactly when it is true in the standard
  model and the matrix holds at every nonstandard element of every
  countable model.
* `counter_model`: if the sentence is true in the standard model and not
  derivable, some countable model has a nonstandard element at which the
  matrix fails.

The module imports the completeness theorem and `OrdinaryDerivability`
only; its import closure has fewer than thirty modules of this library,
against about three thousand for `TerminalModelScalar`.

No analytic statement is proved here. Neither side of either equivalence
is proved: the truth of the sentence in the standard model and its truth
at nonstandard elements are both open in this library. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryModelDerivability

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open LeanProofs.IPRA.Foundations.NegativeTranslation (Retained)
open LeanProofs.IPRA.Foundations.ModelCompleteness
  (PRAModel pra_of_models pra_of_nonstandard_and_standard)
open LeanProofs.IPRA.PTm (num)
open OrdinaryDerivability
  (excessAt matrix matrix_eq matrix_QF rh_eq value_zero true_of_derivable)
open scoped Fm

/-- The sentence is in the fragment that the negative translation retains. -/
theorem retained : Retained RiemannIPRA.RH := by
  rw [rh_eq]
  exact .all (.qf matrix_QF)

/-- In a model of the sentence the matrix holds at every element. -/
theorem holds_at (M : PRAModel) (h : M.tm.Holds RiemannIPRA.RH Fin.elim0) (x : M.V) :
    M.tm.Holds matrix ![x] := by
  have all : ∀ y : M.V, M.tm.Holds matrix (Fin.cases y Fin.elim0) := h
  have e : (Fin.cases x Fin.elim0 : Fin 1 → M.V) = ![x] := by
    funext i; fin_cases i; rfl
  rw [← e]
  exact all x

/-- Under the truth of the sentence in the standard model, each numeral instance of the matrix is
derivable. The derivation is the evaluation of the two closed terms. -/
theorem at_numeral (truth : naturalTerms.Holds RiemannIPRA.RH Fin.elim0) (k : ℕ) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] matrix.subst (Syn.inst (num k)) := by
  have p := LeanProofs.IPRA.eval_eq (Γ := ([] : List (Fm PTm 0))) (fun _ : Fin 1 => k) excessAt
    (PTm.zero : PTm 1) (value_zero truth _)
  have s : (fun i : Fin 1 => num ((fun _ : Fin 1 => k) i)) = Syn.inst (num k) := by
    funext i; fin_cases i; rfl
  rw [s] at p
  rw [matrix_eq]
  exact p

/-- The sentence is derivable in iPRA exactly when it holds in every countable model of the
axioms. From left to right this is soundness, from right to left the completeness theorem. -/
theorem derivable_iff_models :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH) ↔
      ∀ M : PRAModel, M.tm.Holds RiemannIPRA.RH Fin.elim0 :=
  ⟨fun h M => M.sound h Fin.elim0 (fun _ hm => nomatch hm), pra_of_models retained⟩

/-- The sentence is derivable in iPRA exactly when it is true in the standard model and its matrix
holds at every nonstandard element of every countable model. -/
theorem derivable_iff_nonstandard :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH) ↔
      (naturalTerms.Holds RiemannIPRA.RH Fin.elim0 ∧
        ∀ (M : PRAModel) (x : M.V), M.Nonstandard x → M.tm.Holds matrix ![x]) := by
  constructor
  · intro h
    exact ⟨true_of_derivable h, fun M x _ => holds_at M (derivable_iff_models.mp h M) x⟩
  · rintro ⟨truth, non⟩
    rw [rh_eq]
    exact pra_of_nonstandard_and_standard matrix_QF (at_numeral truth) non

/-- If the sentence is true in the standard model and not derivable, then some countable model has
a nonstandard element at which the matrix fails. -/
theorem counter_model (truth : naturalTerms.Holds RiemannIPRA.RH Fin.elim0)
    (h : ¬(([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH)) :
    ∃ (M : PRAModel) (x : M.V), M.Nonstandard x ∧ ¬M.tm.Holds matrix ![x] := by
  by_contra none
  refine h (derivable_iff_nonstandard.mpr ⟨truth, fun M x ns => ?_⟩)
  by_contra fails
  exact none ⟨M, x, ns, fails⟩

#print axioms derivable_iff_models
#print axioms derivable_iff_nonstandard
#print axioms counter_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryModelDerivability
