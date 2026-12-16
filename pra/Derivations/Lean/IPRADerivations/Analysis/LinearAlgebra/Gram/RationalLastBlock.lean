import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastSummand
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameReader
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockStack

/-! # The last summand over a rational algebra

The inclusion stacks a zero column over the identity. Its reader is
the final block row of the full identity matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_id
  isBlockAlgMat_zero isBlockAlgMat_congr_matEq)
open RationalBlockMatrices (subst_vcatMat subst_subMat)
open RationalBlockRank (stack_field rowSelector row_in_field)
open RationalBlockTriangular (subst_zeroMat)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a p h t v : PTm n}

theorem inclusion_block (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (width : Γ ⊢[PRAAx] p ≐ t*h) (size : Γ ⊢[PRAAx] v ≐ t+one) :
    Γ ⊢[PRAAx] isBlockAlgMat E a v one h (inclusion p h) := by
  have col := stack_field (isBlockAlgMat_zero E a t one h) (isBlockAlgMat_id E a one h alg)
  ipra_rw [one_mul h] at col using [subst_isBlockAlgMat,subst_vcatMat,subst_identityMat,subst_zeroMat]
  ipra_rw [width,size] using [subst_isBlockAlgMat,subst_inclusion]
  exact col

theorem reader_block (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (width : Γ ⊢[PRAAx] p ≐ t*h) (size : Γ ⊢[PRAAx] v ≐ t+one) :
    Γ ⊢[PRAAx] isBlockAlgMat E a one v h (reader p h) := by
  have last : Γ ⊢[PRAAx] lt t v := by ipra_le! with [size]
  have dim : Γ ⊢[PRAAx] v*h ≐ p+h := by ipra_rw [size,width]; ipra_ring
  refine isBlockAlgMat_congr_matEq (matEq_symm ?_) (row_in_field alg last)
  unfold rowSelector
  ipra_rw [one_mul h,dim,← width] using [subst_matEq,subst_subMat,subst_reader,subst_identityMat]
  exact Coordinates.last_reader p h

#print axioms inclusion_block
#print axioms reader_block

end LeanProofs.IPRA.Analysis.RationalMetricGraph
