import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Deriving `p`-integrality of rational matrix expressions -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixIntegralityTactic

open Lean Elab Tactic

/-- Prove `integralRect` by following the matrix constructors. Use local
hypotheses and optional extra facts `[h₁, h₂, …]` for primality and the
integrality of scalar and matrix inputs. A known integral subexpression
takes precedence over decomposing it.

With `using e`, first transport along `e : Γ ⊢[PRAAx] matEq target source M N`.
This requires `wellFormedRect target M N` even if `source` is integral.
The tactic checks well-formedness from constructors or a supplied proof. -/
syntax "ipra_mat_integral" (" [" term,+ "]")? (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| ipra_mat_integral $[[$hs,*]]? $[using $eq]?) => focus do
    let (_, _, goal) ← SequentMeta.parsePrfGoal (← getMainGoal)
    unless goal.consumeMData.isAppOf ``RationalMatrixAlgebra.integralRect do
      throwError "ipra_mat_integral expects an integralRect goal"
    for h in (hs.map (·.getElems) |>.getD #[]) do
      let id := mkIdent (← mkFreshUserName `integral_fact)
      evalTactic (← `(tactic| have $id := $h))
    if let some e := eq then
      evalTactic (← `(tactic|
        refine RationalMatrixAlgebra.integralRect_congr_matEq _ _ _ _ _ ?_ ?_ $e ?_))
    -- Match the outer constructor without reducing matrix codes to table programs.
    evalTactic (← `(tactic| (all_goals
      repeat' with_reducible first
        | assumption
        | apply RationalMatrixAlgebra.integralRect_matMul
        | apply RationalMatrixAlgebra.integralRect_identityMat
        | apply RationalMatrixTranspose.integralRect_transpose
        | apply RationalLocalInversion.integralRect_scaleMat
        | apply RationalMatrixTraceAndProjectors.integralRect_matSub
        | apply RationalBlockTriangular.integralRect_matAdd
        | apply RationalBlockTriangular.integralRect_matNeg
        | apply RationalBlockTriangular.integralRect_zeroMat
        | apply RationalBlockMatrices.integralRect_hcatMat
        | apply RationalBlockMatrices.integralRect_vcatMat
        | apply RationalBlockMatrices.integralRect_blockDiagMat
        | apply RationalBlockTriangular.integralRect_blockLowerTri
        | apply RationalBlockTriangular.integralRect_blockUpperTri
        | apply RationalMatrixAlgebra.wellFormedRect_matMul
        | apply RationalMatrixAlgebra.wellFormedRect_identityMat
        | apply RationalMatrixTranspose.wellFormedRect_transpose
        | apply RationalLocalInversion.wellFormedRect_scaleMat
        | apply RationalMatrixTraceAndProjectors.wellFormedRect_matSub
        | apply RationalBlockTriangular.wellFormedRect_matAdd
        | apply RationalBlockTriangular.wellFormedRect_matNeg
        | apply RationalBlockTriangular.wellFormedRect_zeroMat)))
    done

end LeanProofs.IPRA.Analysis.RationalMatrixIntegralityTactic
