import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockKernel

/-! # The kernel projection is linear over the represented field -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isBlockAlgMat
  isBlockAlgMat_id isBlockAlgMat_sub isBlockAlgMat_matMul)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra (matMul matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A u v h : PTm n}

theorem kernel_field (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) :
    let P := projection A u v h
    Γ ⊢[PRAAx] isBlockAlgMat E a v v h P ⋏
      matEq (matMul A P (u*h) (v*h) (v*h)) (zeroMat (u*h) (v*h)) (u*h) (v*h) := by
  have alg := (isRatField_comm field).andE₁
  have hc := (invariant field ha (le_refl v)).andE₁
  exact .andI (isBlockAlgMat_sub (isBlockAlgMat_id E a v h alg)
    (isBlockAlgMat_matMul alg hc ha)) (projection_zero field ha)

#print axioms kernel_field

end LeanProofs.IPRA.Analysis.RationalBlockRank
