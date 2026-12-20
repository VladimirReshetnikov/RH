import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DirichletModelDerivability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticEquivalenceOrdinary

/-!
# The judgment for `RiemannIPRA.GRH` in terms of the usual Dirichlet GRH

`DirichletModelDerivability` separates standard and nonstandard inputs.
The semantic equivalence identifies truth on the standard inputs with
the usual Dirichlet GRH. Neither condition is proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletHypothesisDerivability

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open scoped Fm

/-- The GRH sentence is derivable in iPRA exactly when the usual Dirichlet GRH holds and the matrix
of the sentence holds at every pair of elements of a countable model of which at least one is
nonstandard. -/
theorem derivable_iff_usualDirichletGRH :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH) ↔
      (SemanticConverse.UsualDirichletGRH ∧
        ∀ (M : PRAModel) (d t : M.V), (M.Nonstandard d ∨ M.Nonstandard t) →
          M.tm.Holds matrix₂ ![t, d]) := by
  rw [derivable_iff_nonstandard, SemanticForward.literal_grh_iff_dirichlet_grh]

#print axioms derivable_iff_usualDirichletGRH

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletHypothesisDerivability
