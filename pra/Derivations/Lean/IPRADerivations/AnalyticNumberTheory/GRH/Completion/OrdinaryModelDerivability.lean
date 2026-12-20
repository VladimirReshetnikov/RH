import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HypothesisModelDerivability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryDerivability

/-! Ordinary RH as a statement about countable models.

Apply the criterion for a universal quantifier-free matrix to the
one-variable equation defining RH. If the equation holds on the natural
numbers, failure of derivability requires a nonstandard counterexample.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryModelDerivability

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open LeanProofs.IPRA.Foundations.NegativeTranslation (Retained)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.PTm (num)
open OrdinaryDerivability
  (excessAt matrix matrix_eq matrix_QF value_zero)
open scoped Fm

/-- The sentence is in the fragment that the negative translation retains. -/
theorem retained : Retained RiemannIPRA.RH :=
  HypothesisModelDerivability.rh_retained

/-- In a model of the sentence the matrix holds at every element. -/
theorem holds_at (M : PRAModel) (h : M.tm.Holds RiemannIPRA.RH Fin.elim0) (x : M.V) :
    M.tm.Holds matrix ![x] :=
  (ModelCriteria.holds_univ M.tm matrix).mp h ![x]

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
  HypothesisModelDerivability.rh_iff_models

/-- The sentence is derivable in iPRA exactly when it is true in the standard model and its matrix
holds at every nonstandard element of every countable model. -/
theorem derivable_iff_nonstandard :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH) ↔
      (naturalTerms.Holds RiemannIPRA.RH Fin.elim0 ∧
        ∀ (M : PRAModel) (x : M.V), M.Nonstandard x → M.tm.Holds matrix ![x]) := by
  refine (ModelCriteria.derivable_iff_nonstandard matrix_QF).trans (and_congr Iff.rfl ?_)
  constructor
  · exact fun h M x ns => h M ![x] ⟨0, ns⟩
  · rintro h M e ⟨i, ns⟩
    fin_cases i
    have he : ![e 0] = e := by funext j; fin_cases j; rfl
    exact he ▸ h M (e 0) ns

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
