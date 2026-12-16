import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarTensorMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorLift

/-! # Scalar compatibility of the source constructed from a middle embedding -/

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

open RationalKroneckerProduct (matKron_id)
open RationalStarAlgebraTraceForm (isRatAlg)
variable {a b : PTm n}

theorem respects_evaluator (u : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h) :
    Γ ⊢[PRAAx] respectsRect (evaluator E u h) (evaluator E (u*h) h) (evaluator E u h)
      (u*h) ((u*h)*h) h := by
  refine respectsRect_congr (respects_linear (identityMat (u*h)) u (u*h) alg) ?_
  exact matEq_trans (matMul_congr_right _ (u*h) ((u*h)*h) ((u*h)*h) (matKron_id (u*h) h))
    (matMul_id_right _ (u*h) ((u*h)*h))

theorem respects_source (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (emb : Γ ⊢[PRAAx] respectsRect K (evaluator E u h) X b (u*h) h) :
    Γ ⊢[PRAAx] respectsRect K (evaluator E (u*h) h) (source E X b u h) b ((u*h)*h) h :=
  respectsRect_mul emb (respects_evaluator u alg)

#print axioms respects_evaluator
#print axioms respects_source

end LeanProofs.IPRA.Analysis.RationalSplitColumn
