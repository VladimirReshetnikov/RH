import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorScalar

/-! # Extending a map after left multiplication by a regular scalar -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat_matKron)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric inRegAlg isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h W : PTm n}

theorem linear_left (V v N : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) :
    Γ ⊢[PRAAx] matEq (matMul (blockMetric W v h) (linear E V v N h) (v*h) (v*h) (N*h))
      (linear E (matMul (blockMetric W v h) V (v*h) (v*h) N) v N h) (v*h) (N*h) :=
  extend_intertwine V N (evaluator_action alg (isBlockAlgMat_matKron (identityMat v) W E a v v h hw))

#print axioms linear_left

end LeanProofs.IPRA.Analysis.RationalSplitColumn
