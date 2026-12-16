import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorGeneral

/-! # Evaluation of the linear extension and recovery at the unit -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq matKron_id)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric regRep subst_regRep regRep_algMul
  isRatAlg subst_isRatAlg inRegAlg subst_inRegAlg algCoords regRep_congr_matEq stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a W D A B V X Y v N h j m r z : PTm n}

theorem evaluate (E V v N h z : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (linear E V v N h) (inject N h z) (v*h) (N*h) N)
      (matMul (blockMetric (regRep E h z) v h) V (v*h) (v*h) N) (v*h) N :=
  matEq_trans (vector_product E V v N h z)
    (matMul_congr_left V _ _ N (evaluator_vector E v h z))

theorem linear_unit (V v N : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h) :
    Γ ⊢[PRAAx] matEq (matMul (linear E V v N h) (inject N h a) (v*h) (N*h) N) V (v*h) N := by
  have unit := matEq_trans (matKron_congr_matEq (matEq_refl (identityMat v) v v)
    (RationalStarAlgebraTraceForm.isRatAlg_leftUnit alg)) (matKron_id v h)
  exact matEq_trans (evaluate E V v N h a)
    (matEq_trans (matMul_congr_left V _ _ N unit) (matMul_id_left V _ N))

#print axioms linear_unit

end LeanProofs.IPRA.Analysis.RationalSplitColumn
