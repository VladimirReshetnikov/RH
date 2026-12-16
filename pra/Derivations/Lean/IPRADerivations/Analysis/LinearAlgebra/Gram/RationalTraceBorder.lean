import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSplit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # The trace form of a scalar border

The trace metric repeats on the first g summands and carries the
scalar factor only on the final summand. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat blockDiagMat_mul)
open RationalBlockTriangular (matEq_blockDiagMat)
open RationalBorderMetric (symmetric_block)
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl)
open RationalKroneckerProduct (symmetric_matKron)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_scaleMat)
open RationalPositiveDefiniteInverse (symmetric_of_matEq_transpose symmetric_to_matEq_transpose)
open RationalStarAlgebraTraceForm (blockMetric traceForm)
open RationalSymmetricFactorization (symmetric subst_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trace_border (T N g h : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat (blockMetric T g h) (scaleMat (natCode N) T h h) (g*h) h)
      (traceForm T (blockDiagMat (identityMat (g*h)) (border N h) (g*h) h) (g+one) h)
      ((g+one)*h) ((g+one)*h) := by
  have dim : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  unfold traceForm
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  refine matEq_symm (matEq_trans (matMul_congr_left _ _ _ _ (trace_split T g h)) ?_)
  refine matEq_trans (blockDiagMat_mul _ _ _ _ (g*h) h) (matEq_blockDiagMat (matMul_id_right _ _ _) ?_)
  exact matEq_trans (scaleMat_mul_left _ T _ h h h)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right T h h))

theorem trace_border_symmetric {T h : PTm n} (N g : PTm n) (st : Γ ⊢[PRAAx] symmetric T h) :
    Γ ⊢[PRAAx] symmetric (blockDiagMat (blockMetric T g h) (scaleMat (natCode N) T h h) (g*h) h)
      ((g+one)*h) := by
  have dim : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  ipra_rw [dim] using [subst_symmetric]
  have top := symmetric_matKron _ T g h (RationalIdentityMetric.sym g) st
  have bot := symmetric_of_matEq_transpose (matEq_trans (transpose_scaleMat (natCode N) T h h)
    (scaleMat_congr_matEq (rationalEq_refl _) (symmetric_to_matEq_transpose st)))
  exact symmetric_block _ _ (g*h) h top bot

#print axioms trace_border
#print axioms trace_border_symmetric

end LeanProofs.IPRA.Analysis.RationalMetricGraph
