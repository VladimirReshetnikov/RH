import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts

/-! # Sylvester's determinant identity

Multiply the block matrices [I, A; 0, I] and [I, −A; B, I] in both
orders. Both products are lower triangular by blocks, with just one
diagonal block contributing to each determinant. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq)
open RationalBlockPartitions (blocks dot product_row)
open RationalBlockTriangular (blockLowerTri zeroMat matAdd matNeg matAdd_comm matAdd_neg_cancel
  matAdd_congr_matEq matMul_zero_left matMul_zero_right matAdd_zero_left matAdd_zero_right
  matEq_vcatMat matMul_vcat_left matEq_hcatMat determinant_blockLowerTri_id_left
  determinant_blockLowerTri_id_right)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem lower_product (X Y Z W A B C D m h : PTm n) {L R : PTm n}
    (tl : Γ ⊢[PRAAx] matEq (dot X Y A C m m h m) L m m)
    (tr : Γ ⊢[PRAAx] matEq (dot X Y B D m m h h) (zeroMat m h) m h)
    (br : Γ ⊢[PRAAx] matEq (dot Z W B D h m h h) R h h) :
    Γ ⊢[PRAAx] matEq
      (matMul (blocks X Y Z W m h m h) (blocks A B C D m h m h) (m+h) (m+h) (m+h))
      (blockLowerTri L (dot Z W A C h m h m) R m h) (m+h) (m+h) := by
  have top := matEq_trans (product_row X Y A B C D m m h m h) (matEq_hcatMat tl tr)
  have bot := matEq_trans (product_row Z W A B C D h m h m h)
    (matEq_hcatMat (matEq_refl _ h m) br)
  exact matEq_trans (matMul_vcat_left _ _ _ m h (m+h) (m+h)) (matEq_vcatMat top bot)

theorem sylvester (A B m h : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (matAdd (identityMat m) (matMul A B m h m) m m) m)
      (determinant (matAdd (identityMat h) (matMul B A h m h) h h) h) := by
  let I := identityMat m
  let J := identityMat h
  let O := zeroMat h m
  let N := matNeg A m h
  let X := blocks I A O J m h m h
  let Y := blocks I N B J m h m h
  have ii := matMul_id_left (Γ := Γ) I m m
  have jj := matMul_id_left (Γ := Γ) J h h
  have cancel := matAdd_neg_cancel (Γ := Γ) A m h
  have xy := lower_product I A O J I N B J m h
    (matAdd_congr_matEq ii (matEq_refl (matMul A B m h m) m m))
    (matEq_trans (matAdd_congr_matEq (matMul_id_left N m h) (matMul_id_right A m h))
      (matEq_trans (matAdd_comm N A m h) cancel))
    (matEq_trans (matAdd_congr_matEq (matMul_zero_left h m h N) jj) (matAdd_zero_left J h h))
  have yx := lower_product I N B J I A O J m h
    (matEq_trans (matAdd_congr_matEq ii (matMul_zero_right m h m N)) (matAdd_zero_right I m m))
    (matEq_trans (matAdd_congr_matEq (matMul_id_left A m h) (matMul_id_right N m h)) cancel)
    (matEq_trans (matAdd_congr_matEq (matEq_refl (matMul B A h m h) h h) jj) (matAdd_comm _ J h h))
  have left := rationalEq_trans (determinant_congr_matEq _ _ _ xy) (determinant_blockLowerTri_id_right _ _ m h)
  have right := rationalEq_trans (determinant_congr_matEq _ _ _ yx) (determinant_blockLowerTri_id_left _ _ m h)
  refine rationalEq_trans (rationalEq_symm left) (rationalEq_trans ?_ right)
  exact rationalEq_trans (determinant_matMul X Y (m+h)) (rationalEq_trans
    (rationalEq_of_eq (multiply_commutative _ _)) (rationalEq_symm (determinant_matMul Y X (m+h))))

#print axioms sylvester

end LeanProofs.IPRA.Analysis.RationalBlockRank
