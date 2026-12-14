import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryModelDerivability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticEquivalenceOrdinary

/-!
# The judgment for `RiemannIPRA.RH` in terms of the Riemann hypothesis

`OrdinaryModelDerivability.derivable_iff_nonstandard` splits the judgment
`[] ⊢[PRAAx] RiemannIPRA.RH` into the truth of the sentence in the standard natural numbers and a
condition at the nonstandard elements of countable models.
`SemanticEquivalenceOrdinary.literal_rh_iff_riemannHypothesis` identifies the first part with
Mathlib's `RiemannHypothesis`. This module joins the two.

* `derivable_iff_riemannHypothesis`: the judgment holds exactly when `RiemannHypothesis` holds and
  the matrix of the sentence holds at every nonstandard element of every countable model of the
  axioms.
* `not_derivable_of_not_riemannHypothesis`: if the hypothesis fails there is no derivation.
* `nonstandard_counterexample`: if the hypothesis holds and there is no derivation, some countable
  model has a nonstandard element at which the matrix fails.
* `trichotomy`: one of the three cases holds: there is a derivation; the hypothesis fails; the
  hypothesis holds and there is such a nonstandard counterexample.

So what a derivation needs beyond the Riemann hypothesis itself lies entirely at nonstandard
elements. Nothing here decides which of the three cases holds.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryHypothesisDerivability

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryDerivability (matrix)
open OrdinaryModelDerivability (derivable_iff_nonstandard counter_model)
open SemanticEquivalenceOrdinary (literal_rh_iff_riemannHypothesis literal_rh_of_riemannHypothesis)
open SemanticForwardOrdinary (riemannHypothesis_of_derivation)
open scoped Fm

/-- The sentence `RiemannIPRA.RH` is derivable in iPRA exactly when Mathlib's `RiemannHypothesis`
holds and the matrix of the sentence holds at every nonstandard element of every countable model of
the axioms. -/
theorem derivable_iff_riemannHypothesis :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH) ↔
      (RiemannHypothesis ∧
        ∀ (M : PRAModel) (x : M.V), M.Nonstandard x → M.tm.Holds matrix ![x]) := by
  rw [derivable_iff_nonstandard, literal_rh_iff_riemannHypothesis]

/-- If the Riemann hypothesis fails, the sentence has no derivation. -/
theorem not_derivable_of_not_riemannHypothesis (h : ¬RiemannHypothesis) :
    ¬(([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH) :=
  fun d => h (riemannHypothesis_of_derivation d)

/-- If the Riemann hypothesis holds and the sentence has no derivation, then some countable model
of the axioms has a nonstandard element at which the matrix fails. -/
theorem nonstandard_counterexample (h : RiemannHypothesis)
    (nd : ¬(([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH)) :
    ∃ (M : PRAModel) (x : M.V), M.Nonstandard x ∧ ¬M.tm.Holds matrix ![x] :=
  counter_model (literal_rh_of_riemannHypothesis h) nd

/-- One of three cases holds: the sentence is derivable; the Riemann hypothesis fails; or the
hypothesis holds and the matrix fails at a nonstandard element of a countable model. -/
theorem trichotomy :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH) ∨ ¬RiemannHypothesis ∨
      (RiemannHypothesis ∧
        ∃ (M : PRAModel) (x : M.V), M.Nonstandard x ∧ ¬M.tm.Holds matrix ![x]) := by
  by_cases d : ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH
  · exact Or.inl d
  · by_cases h : RiemannHypothesis
    · exact Or.inr (Or.inr ⟨h, nonstandard_counterexample h d⟩)
    · exact Or.inr (Or.inl h)

#print axioms derivable_iff_riemannHypothesis
#print axioms trichotomy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryHypothesisDerivability
