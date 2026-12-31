import IPRADerivations.Foundations.GeneratedModels.Projection
import IPRADerivations.Foundations.TraceClosure
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryDominantReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryModelDerivability

/-! It suffices to test the RH matrix on the query coordinate in the
same generated models as the cofinal determinant estimates. Only the
cutoff is required to exceed all query bounds. The query may be a
numeral. This equivalence needs no separate hypothesis of standard
truth, and does not establish the required estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open NearRowsCofinal (cutoffCoordinate)
open TerminalModelHull (hull point generated reflect)
open TerminalModelNumerals (Generated)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open OrdinaryDerivability (excessAt matrix matrix_eq rh_of_matrix)
open OrdinaryModelDerivability (holds_at derivable_iff_models)

variable {Γ : List (Fm PTm 1)}

variable (M : PRAModel) (x : M.V)

theorem query_matrix :
    M.tm.Holds (queryBound excessAt ≐ queryBound zero) ![x] ↔
      M.tm.Holds matrix ![M.tm.eval (sndT (var 0)) ![x]] := by
  have h := LeanProofs.IPRA.Foundations.GeneratedModels.pull M x (sndT (var 0)) matrix
  rw [matrix_eq,Fm.subst_eq] at h
  simp only [queryBound,scalarAt,Foundations.TraceClosure.const_vec]
  exact h

theorem derivable_iff_dominant_queries :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH) ↔
      ∀ (N : PRAModel) (z : N.V), Generated N z → dominates N z →
        N.tm.Holds matrix ![N.tm.eval (sndT (var 0)) ![z]] := by
  constructor
  · intro h N z _ _
    exact holds_at N (derivable_iff_models.mp h N) _
  · intro h
    apply rh_of_matrix
    rw [matrix_eq]
    exact query_reflection _ _ fun N z gen dom => (query_matrix N z).mpr (h N z gen dom)

theorem dominant_counterexample
    (h : ¬(([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH)) :
    ∃ (N : PRAModel) (z : N.V), Generated N z ∧ dominates N z ∧
      ¬N.tm.Holds matrix ![N.tm.eval (sndT (var 0)) ![z]] := by
  by_contra none
  refine h (derivable_iff_dominant_queries.mpr (fun N z gen dom => ?_))
  by_contra fails
  exact none ⟨N,z,gen,dom,fails⟩

#print axioms query_matrix
#print axioms derivable_iff_dominant_queries
#print axioms dominant_counterexample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
