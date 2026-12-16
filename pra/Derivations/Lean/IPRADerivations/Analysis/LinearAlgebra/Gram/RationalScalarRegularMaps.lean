import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarBasisTest
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorAction

/-! # Regular scalar action on the matrix of a column extension -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalStarAlgebraTraceForm (stdCol subst_stdCol blockMetric subst_blockMetric)
variable {K L X Y E u v h j z : PTm n}

open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg regRep_stdCol inRegAlg_congr_matEq
  inRegAlg_regRep)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
variable {a V : PTm n}

theorem respectsAt_evaluator
    (hj : Γ ⊢[PRAAx] lt j h)
    (ok : Γ ⊢[PRAAx] matEq (matMul X (blockMetric (entry E j) v h) (u*h) (v*h) (v*h))
      (matMul (blockMetric (entry E j) u h) X (u*h) (u*h) (v*h)) (u*h) (v*h)) :
    Γ ⊢[PRAAx] respectsAt (evaluator E u h) (evaluator E v h) X (u*h) (v*h) h (stdCol h j) :=
  matEq_trans (matMul_congr_right X (u*h) (v*h) (v*h) (evaluator_pick E v hj))
    (matEq_trans ok (matMul_congr_left X (u*h) (u*h) (v*h) (matEq_symm (evaluator_pick E u hj))))

theorem respects_linear (V u v : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h) :
    Γ ⊢[PRAAx] respectsRect (evaluator E u h) (evaluator E v h) (linear E V u v h)
      (u*h) (v*h) h := by
  apply respectsRect_of_basis
  unfold respectsBasis
  ipra_enter [hj] with [alg] using [subst_respectsAt,subst_stdCol,subst_evaluator,subst_linear,subst_isRatAlg]
  apply respectsAt_evaluator hj
  have reg := inRegAlg_congr_matEq (regRep_stdCol _ _ _ hj) (inRegAlg_regRep _ _ _ _ alg)
  exact linear_scalar _ _ _ alg reg

#print axioms respectsAt_evaluator
#print axioms respects_linear

end LeanProofs.IPRA.Analysis.RationalSplitColumn
