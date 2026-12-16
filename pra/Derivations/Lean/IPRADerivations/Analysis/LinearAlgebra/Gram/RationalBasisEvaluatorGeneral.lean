import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorLinear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorRead
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Tensoring with an arbitrary vector acts by its regular representation -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem advance {E u z h j : PTm n} (hj : Γ ⊢[PRAAx] lt j h)
    (ih : Γ ⊢[PRAAx] evaluates E u h (initial z h j)) :
    Γ ⊢[PRAAx] evaluates E u h (initial z h (succ j)) :=
  evaluates_congr (matEq_symm (initial_succ z hj))
    (evaluates_add ih (evaluates_scale _ (evaluates_basis E u hj)))

theorem evaluator_vector (E u h z : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (evaluator E u h) (inject (u*h) h z) (u*h) ((u*h)*h) (u*h))
      (blockMetric (regRep E h z) u h) (u*h) (u*h) := by
  suffices all : ∀ k : PTm n, (Γ ⊢[PRAAx] le k h) → (Γ ⊢[PRAAx] evaluates E u h (initial z h k)) from
    evaluates_congr (initial_full z h) (all h (le_refl h))
  intro k hk
  ipra_binduct_upto k using [subst_evaluates,subst_initial]
  · exact evaluates_congr (matEq_symm (initial_zero z h)) (evaluates_zero E u h)
  · ipra_step [ih,hlt] with [hk]
    exact advance (le_trans hlt hk) ih

#print axioms evaluator_vector

end LeanProofs.IPRA.Analysis.RationalSplitColumn
