import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Computing adjoint blocks without trace denominators

In coordinates, applying the involution to a regular representation
amounts to conjugating its matrix by the involution matrix itself.
This gives an integral representative when both factors are integral. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_at)
open RationalBlockSchur (blk)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram isStarAlg algCoords regRep_algStar
  starAdjoint blk_starAdjoint_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h M u v i j : PTm n}

theorem adjoint_conjugate (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a u v h M)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j u) :
    let T := basisTraceGram E C h
    Γ ⊢[PRAAx] matEq (blk (starAdjoint T M u v h) i j h)
      (matMul C (matMul (blk M j i h) C h h h) h h h) h h := by
  intro T
  let x := algCoords (blk M j i h) a h
  have rep := isBlockAlgMat_at block hj hi
  have adj := blk_starAdjoint_regRep E a C T M u v h i j x star (matEq_refl T h h) nz hi hj rep
  refine matEq_trans adj (matEq_trans (regRep_algStar E a C h x star) ?_)
  exact matEq_symm (matMul_congr_right C h h h (matMul_congr_left C h h h rep))

#print axioms adjoint_conjugate

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
