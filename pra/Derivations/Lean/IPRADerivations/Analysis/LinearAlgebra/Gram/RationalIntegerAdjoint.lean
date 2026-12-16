import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAdjointBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAdjointConjugate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualPairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # An integral involution preserves integrality of the trace adjoint

The trace inverse in the definition of the adjoint may have
denominators. Each normalized output block is nevertheless equal
to an explicit product of integral matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockSchur (blk subst_blk)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalResidualBlock (integer_of_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram isStarAlg subst_isStarAlg
  starAdjoint subst_starAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h M u v i j : PTm n}

theorem integer_adjoint_block (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (ic : Γ ⊢[PRAAx] integerMatrix C h)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a u v h M)
    (im : Γ ⊢[PRAAx] integerRect M (u*h) (v*h))
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] integerMatrix (blk (starAdjoint (basisTraceGram E C h) M u v h) i j h) h :=
  integer_of_matEq (wf_blk (wellFormedRect_matMul _ _ _ _ _) hi hj)
    (adjoint_conjugate star nz block hi hj) (integer_mul ic (integer_mul (integer_blk im hj hi) ic))

theorem integer_adjoint (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (ic : Γ ⊢[PRAAx] integerMatrix C h)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a u v h M)
    (im : Γ ⊢[PRAAx] integerRect M (u*h) (v*h)) :
    Γ ⊢[PRAAx] integerRect (starAdjoint (basisTraceGram E C h) M u v h) (v*h) (u*h) := by
  apply integer_of_blocks
  unfold integerBlocks
  ipra_enter [hi,hj] with [star,nz,ic,block,im] using [subst_isStarAlg,subst_nonzero,
    subst_determinant,subst_basisTraceGram,subst_integerMatrix,subst_isBlockAlgMat,
    subst_integerRect,subst_blk,subst_starAdjoint]
  exact integer_adjoint_block star nz ic block im hi hj

#print axioms integer_adjoint

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
