import IPRADerivations.Foundations.ModelCriteria
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HypothesisModelDerivability

/-!
# Countable model criterion for the Dirichlet GRH sentence

The two variables of the matrix are the cutoff offset and the degree offset.
On standard inputs, quantifier-free transfer gives the matrix in every model.
Derivability therefore reduces to truth in the natural numbers and truth at
pairs with at least one nonstandard component.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletHypothesisDerivability

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations
open scoped Fm

/-- The matrix of the GRH sentence: the degree offset is variable one, the cutoff offset variable
zero. -/
def matrix₂ : Fm PTm 2 :=
  RHHierarchy.atom RiemannIPRA.excess (Syn.var 1) PTm.zero PTm.zero (PTm.succ PTm.zero) (Syn.var 0)

theorem grh_eq : RiemannIPRA.GRH = Fm.all (Fm.all matrix₂) := rfl

/-- In a model of the sentence the matrix holds at every pair of elements. -/
theorem holds_at (M : PRAModel) (h : M.tm.Holds RiemannIPRA.GRH Fin.elim0) (d t : M.V) :
    M.tm.Holds matrix₂ ![t, d] :=
  (ModelCriteria.holds_univ M.tm matrix₂).mp h ![t, d]

/-- If the sentence is true in the standard natural numbers, its matrix holds at every pair of
numerals of every countable model. -/
theorem holds_at_numerals (truth : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) (M : PRAModel)
    (d₀ t₀ : ℕ) : M.tm.Holds matrix₂ ![M.numVal t₀, M.numVal d₀] := by
  have hvec : (fun i : Fin 2 => M.numVal ((![t₀, d₀] : Fin 2 → ℕ) i)) =
      ![M.numVal t₀, M.numVal d₀] := by
    funext i; fin_cases i <;> rfl
  rw [← hvec]
  exact ModelCriteria.at_numerals (φ := matrix₂) trivial truth M ![t₀, d₀]

/-- The GRH sentence is derivable in iPRA exactly when it is true in the standard natural numbers
and its matrix holds at every pair of elements of a countable model of which at least one is
nonstandard. -/
theorem derivable_iff_nonstandard :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH) ↔
      (naturalTerms.Holds RiemannIPRA.GRH Fin.elim0 ∧
        ∀ (M : PRAModel) (d t : M.V), (M.Nonstandard d ∨ M.Nonstandard t) →
          M.tm.Holds matrix₂ ![t, d]) := by
  refine (ModelCriteria.derivable_iff_nonstandard (φ := matrix₂) trivial).trans (and_congr Iff.rfl ?_)
  constructor
  · intro h M d t hn
    apply h M ![t, d]
    exact hn.elim (fun hd => ⟨1, hd⟩) (fun ht => ⟨0, ht⟩)
  · rintro h M e ⟨i, hi⟩
    have pair : e = ![e 0, e 1] := by funext j; fin_cases j <;> rfl
    rw [pair]
    apply h M (e 1) (e 0)
    fin_cases i
    · exact Or.inr hi
    · exact Or.inl hi

#print axioms derivable_iff_nonstandard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletHypothesisDerivability
