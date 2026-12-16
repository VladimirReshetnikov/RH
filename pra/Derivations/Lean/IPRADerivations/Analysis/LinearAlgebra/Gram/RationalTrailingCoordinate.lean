import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPivotLeft
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockStack

/-! # Algebra coordinates of a trailing column

Stack the regular representation below zero blocks. Inversion and
multiplication preserve the block algebra, so every block of the
solution, including its last one, has algebra coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalTrailingMinor

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isBlockAlgMat subst_isBlockAlgMat
  isBlockAlgMat_zero isBlockAlgMat_ratInv isBlockAlgMat_matMul isBlockAlgMat_at)
open RationalBlockMatrices (subMat subst_subMat vcatMat subst_vcatMat)
open RationalBlockRank (single_in_field stack_field)
open RationalBlockSchur (blk)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg regRep subst_regRep algCoords inRegAlg_regRep subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a M t h : PTm n}

theorem trailing_solution (comm : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hm : Γ ⊢[PRAAx] isBlockAlgMat E a (t+one) (t+one) h M)
    (nz : Γ ⊢[PRAAx] nonzero (determinant M ((t+one)*h))) (δ : PTm n) :
    Γ ⊢[PRAAx] isBlockAlgMat E a (t+one) one h
      (matMul (ratInv M ((t+one)*h)) (vcatMat (zeroMat (t*h) h) (regRep E h δ) (t*h) h h)
        ((t+one)*h) ((t+one)*h) h) := by
  have col := stack_field (isBlockAlgMat_zero E a t one h)
    (single_in_field (inRegAlg_regRep E a h δ comm.andE₁))
  have sol := isBlockAlgMat_matMul comm.andE₁ (isBlockAlgMat_ratInv comm hm nz) col
  ipra_rw [one_mul h] at sol using [subst_isBlockAlgMat,subst_matMul,subst_ratInv,
    subst_vcatMat,subst_zeroMat,subst_regRep]
  exact sol

theorem trailing_coordinate (field : Γ ⊢[PRAAx] isRatField E a h)
    (hm : Γ ⊢[PRAAx] isBlockAlgMat E a (t+one) (t+one) h M)
    (nz : Γ ⊢[PRAAx] nonzero (determinant M ((t+one)*h))) (δ : PTm n) :
    let Y := matMul (ratInv M ((t+one)*h)) (vcatMat (zeroMat (t*h) h) (regRep E h δ) (t*h) h h)
      ((t+one)*h) ((t+one)*h) h
    let B := subMat Y (t*h) zero h h
    Γ ⊢[PRAAx] matEq B (regRep E h (algCoords B a h)) h h := by
  have last : Γ ⊢[PRAAx] lt t (t+one) := by ipra_le!
  have block := isBlockAlgMat_at (trailing_solution (isRatField_comm field) hm nz δ) last (le_refl one)
  unfold blk at block
  ipra_rw [zero_mul h] at block using [subst_inRegAlg,subst_subMat]
  exact block

#print axioms trailing_solution
#print axioms trailing_coordinate

end LeanProofs.IPRA.Analysis.RationalTrailingMinor
