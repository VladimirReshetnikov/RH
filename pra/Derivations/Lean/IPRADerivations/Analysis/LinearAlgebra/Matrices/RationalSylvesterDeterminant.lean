import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts

/-! # Sylvester's determinant identity for rational matrices

The two orders of a block multiplication give lower triangular matrices.
This comparison requires no inverses, including for rectangular factors
of zero height or width. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq)
open RationalBlockPartitions (blocks blocks_mul_blocks matEq_blocks)
open RationalBlockTriangular (blockLowerTri determinant_blockLowerTri_id_left
  determinant_blockLowerTri_id_right matAdd matNeg zeroMat matAdd_congr_matEq
  matAdd_comm matAdd_zero_left matAdd_zero_right matAdd_neg_cancel
  matMul_zero_left matMul_zero_right)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem determinant_matMul_comm (A B m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (matMul A B m m m) m)
      (determinant (matMul B A m m m) m) :=
  ipra_chain rationalEq_trans [determinant_matMul A B m,
    rationalEq_of_eq (multiply_commutative (determinant A m) (determinant B m)),
    rationalEq_symm (determinant_matMul B A m)]

/-- For X of size p × q and Y of size q × p, det(I + XY) = det(I + YX). -/
theorem determinant_identity_add_matMul_comm (X Y p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq
      (determinant (matAdd (identityMat p) (matMul X Y p q p) p p) p)
      (determinant (matAdd (identityMat q) (matMul Y X q p q) q q) q) := by
  let U := identityMat p
  let V := identityMat q
  let Z := zeroMat q p
  let N := matNeg X p q
  let A := matAdd U (matMul X Y p q p) p p
  let B := matAdd V (matMul Y X q p q) q q
  let G := blocks U X Z V p q p q
  let F := blocks U N Y V p q p q
  have gf : Γ ⊢[PRAAx] matEq (matMul G F (p+q) (p+q) (p+q))
      (blockLowerTri A Y V p q) (p+q) (p+q) := by
    refine matEq_trans (blocks_mul_blocks U X Z V U N Y V p q p q p q) ?_
    exact matEq_blocks
      (matAdd_congr_matEq (matMul_id_left U p p) (matEq_refl (matMul X Y p q p) p p))
      (ipra_chain matEq_trans [
        matAdd_congr_matEq (matMul_id_left N p q) (matMul_id_right X p q),
        matAdd_comm N X p q, matAdd_neg_cancel X p q])
      (matEq_trans (matAdd_congr_matEq (matMul_zero_left q p p U) (matMul_id_left Y q p))
        (matAdd_zero_left Y q p))
      (matEq_trans (matAdd_congr_matEq (matMul_zero_left q p q N) (matMul_id_left V q q))
        (matAdd_zero_left V q q))
  have fg : Γ ⊢[PRAAx] matEq (matMul F G (p+q) (p+q) (p+q))
      (blockLowerTri U Y B p q) (p+q) (p+q) := by
    refine matEq_trans (blocks_mul_blocks U N Y V U X Z V p q p q p q) ?_
    exact matEq_blocks
      (matEq_trans (matAdd_congr_matEq (matMul_id_left U p p) (matMul_zero_right p q p N))
        (matAdd_zero_right U p p))
      (matEq_trans (matAdd_congr_matEq (matMul_id_left X p q) (matMul_id_right N p q))
        (matAdd_neg_cancel X p q))
      (matEq_trans (matAdd_congr_matEq (matMul_id_right Y q p) (matMul_zero_right q q p V))
        (matAdd_zero_right Y q p))
      (matEq_trans (matAdd_congr_matEq (matEq_refl (matMul Y X q p q) q q) (matMul_id_left V q q))
        (matAdd_comm (matMul Y X q p q) V q q))
  exact ipra_chain rationalEq_trans [
    rationalEq_symm (determinant_blockLowerTri_id_right A Y p q),
    rationalEq_symm (determinant_congr_matEq _ _ _ gf),
    determinant_matMul_comm G F (p+q),
    determinant_congr_matEq _ _ _ fg,
    determinant_blockLowerTri_id_left Y B p q]

#print axioms determinant_matMul_comm
#print axioms determinant_identity_add_matMul_comm

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
