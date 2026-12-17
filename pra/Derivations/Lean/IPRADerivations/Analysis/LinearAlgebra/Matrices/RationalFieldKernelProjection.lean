import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDecomposition

/-! # A field-linear witness for a nontrivial rational kernel

The block elimination retraction is field-linear. Its complementary
projection fixes the rational kernel, so whenever that kernel is
nontrivial the projection itself supplies a nonzero field matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 880000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left)
open RationalInnerInverse (subst_kernel kernel_zero)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A u v h b : PTm n}

theorem projection_field (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E a v v h (projection A u v h) := by
  have alg := (isRatField_comm field).andE₁
  have row := (invariant field ha (le_refl v)).andE₁
  exact isBlockAlgMat_sub (isBlockAlgMat_id _ _ _ _ alg) (isBlockAlgMat_matMul alg row ha)

theorem projection_nontrivial {d : PTm n}
    (rows : Γ ⊢[PRAAx] d ≐ u*h) (cols : Γ ⊢[PRAAx] b ≐ v*h)
    (nz : Γ ⊢[PRAAx] neg (matEq (RationalInnerInverse.kernel A d b) (zeroMat b b) b b)) :
    Γ ⊢[PRAAx] neg (matEq (projection A u v h) (zeroMat b (v*h)) b (v*h)) := by
  ipra_rw [rows,cols] at nz using [subst_matEq,subst_kernel,subst_zeroMat]
  ipra_rw [cols] using [subst_matEq,subst_zeroMat]
  have fix := projection_fixed (u := u) (v := v) (h := h) (kernel_zero (Γ := Γ) A (u*h) (v*h))
  ipra_enter [nil] with [nz,fix]
  exact nz.impE (matEq_trans (matEq_symm fix)
    (matEq_trans (matMul_congr_left _ _ _ _ nil) (matMul_zero_left _ _ _ _)))

theorem projection_columns (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (cols : Γ ⊢[PRAAx] b ≐ v*h) :
    Γ ⊢[PRAAx] matEq (matMul A (projection A u v h) (u*h) b (v*h))
      (zeroMat (u*h) (v*h)) (u*h) (v*h) := by
  ipra_rw [cols] using [subst_matEq,subst_matMul]
  exact projection_zero field ha

#print axioms projection_field
#print axioms projection_nontrivial
#print axioms projection_columns

end LeanProofs.IPRA.Analysis.RationalBlockRank
