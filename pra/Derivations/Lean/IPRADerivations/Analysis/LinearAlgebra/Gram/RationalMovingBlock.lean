import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockHcat
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastMotion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastBlock

/-! # Two algebra-valued tests from the final summand

Concatenation preserves the algebra of blocks. Apply this to the
last coordinate inclusion and its image under an inverse matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_matMul isBlockAlgMat_ratInv)
open RationalBlockMatrices (hcatMat subst_hcatMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a v h U p t : PTm n}

namespace RationalMetricGraph

theorem moving_block (comm : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a v v h U)
    (nz : Γ ⊢[PRAAx] nonzero (determinant U (p+h)))
    (width : Γ ⊢[PRAAx] p ≐ t*h) (size : Γ ⊢[PRAAx] v ≐ t+one) :
    Γ ⊢[PRAAx] isBlockAlgMat E a v two h (movingTests U p h) := by
  have dim : Γ ⊢[PRAAx] v*h ≐ p+h := by ipra_rw [size,width]; ipra_ring
  have count : Γ ⊢[PRAAx] one+one ≐ two := by ipra_ring
  ipra_rw [← dim] at nz using [subst_nonzero,subst_determinant]
  have first := inclusion_block comm.andE₁ width size
  have second := isBlockAlgMat_matMul comm.andE₁ (isBlockAlgMat_ratInv comm block nz) first
  have pair := RationalBlockRank.hcat_field first second
  ipra_rw [dim,one_mul h,count] at pair using [subst_isBlockAlgMat,subst_hcatMat,
    subst_inclusion,subst_matMul,subst_ratInv]
  exact pair

#print axioms moving_block

end RationalMetricGraph

end LeanProofs.IPRA.Analysis
