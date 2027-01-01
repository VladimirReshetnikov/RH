import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSupplement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockStack
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldRowInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Extending an independent list of field rows

A nonzero field row on the current kernel admits a rational section into
that kernel. Correct the old section by this new one to split the stack. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isBlockAlgMat
  subst_isBlockAlgMat isBlockAlgMat_matMul)
open RationalBlockMatrices (hcatMat vcatMat subst_vcatMat)
open RationalBlockPartitions (matMul_vcat_hcat_blocks matEq_blocks identity_blocks)
open RationalBlockTriangular (zeroMat matMul_zero_pair_left)
open RationalFullRankSolver (fullColumns subst_fullColumns right_inverse full_of_right_inverse)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A B r N s m : PTm n}

/-- A section of the lower rows into the kernel of the top rows suffices. -/
theorem RationalFullRankSolver.full_stack_of_kernel {Y D b d : PTm n}
    (full : Γ ⊢[PRAAx] fullColumns (transpose A b d) d b)
    (kill : Γ ⊢[PRAAx] matEq (matMul A D b d m) (zeroMat b m) b m)
    (unit : Γ ⊢[PRAAx] matEq (matMul Y D m d m) (identityMat m) m m) :
    Γ ⊢[PRAAx] fullColumns (transpose (vcatMat A Y b m d) (b+m) d) d (b+m) := by
  let C := RationalFullRankSolver.rightInverse A b d
  let R := matSub C (matMul D (matMul Y C m d b) d m b) d b
  have ac : Γ ⊢[PRAAx] matEq (matMul A C b d b) (identityMat b) b b := right_inverse A b d full
  have top : Γ ⊢[PRAAx] matEq (matMul A R b d b) (identityMat b) b b := by
    unfold R
    ipra_mat_expr [ac,kill]
  have bot : Γ ⊢[PRAAx] matEq (matMul Y R m d b) (zeroMat m b) m b := by
    unfold R
    ipra_mat_expr [unit]
  refine full_of_right_inverse (R := hcatMat R D d b m) ?_
  exact ipra_chain matEq_trans [matMul_vcat_hcat_blocks A Y R D b m d b m,
    matEq_blocks top kill bot unit,matEq_symm (identity_blocks b m)]

namespace RationalBlockRank

def appendAt (A B r s N m j : PTm n) :=
  vcatMat A (takeRow B s N m j) (r*m) m (N*m)

ipra_subst appendAt [subst_vcatMat,subst_takeRow]

/-- A bank with more pivots than the current number of independent rows
supplies a computable row that preserves independence when appended. -/
theorem extend_one
    (hm : Γ ⊢[PRAAx] le one m)
    (field : Γ ⊢[PRAAx] isRatField E a m)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a r N m A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a s N m B)
    (full : Γ ⊢[PRAAx] fullColumns (transpose A (r*m) (N*m)) (N*m) (r*m))
    (room : Γ ⊢[PRAAx] lt r (count B s N m)) :
    let j := nextRow A B r s N m
    let T := appendAt A B r s N m j
    Γ ⊢[PRAAx] lt j s ⋏ isBlockAlgMat E a (succ r) N m T ⋏
      fullColumns (transpose T (succ r*m) (N*m)) (N*m) (succ r*m) := by
  intro j T
  let P := projection A r N m
  let Y := takeRow B s N m j
  let Z := matMul Y P m (N*m) (N*m)
  let U := RationalInnerInverse.inverse Z m (N*m)
  have ok := next_row hm field ha hb room
  have alg := (isRatField_comm field).andE₁
  have y : Γ ⊢[PRAAx] isBlockAlgMat E a one N m Y := takeRow_field alg hb ok.andE₁
  refine .andI ok.andE₁ (.andI ?_ ?_)
  · have mem := stack_field ha y
    ipra_rw [one_mul m,← succ_eq_add_one r] at mem using [subst_isBlockAlgMat,subst_vcatMat]
    exact mem
  · have hz := isBlockAlgMat_matMul alg y (projection_field field ha)
    ipra_rw [one_mul m] at hz using [subst_isBlockAlgMat,subst_matMul]
    have unit := row_right_inverse field hz ok.andE₂
    have killed := matMul_zero_pair_left U m (projection_zero field ha)
    have right : Γ ⊢[PRAAx] matEq (matMul Y (matMul P U (N*m) (N*m) m) m (N*m) m)
        (identityMat m) m m :=
      matEq_trans (matEq_symm (matMul_assoc Y P U m (N*m) (N*m) m)) unit
    ipra_rw [succ_mul r m] using [subst_fullColumns,subst_transpose]
    exact RationalFullRankSolver.full_stack_of_kernel full killed right

#print axioms RationalFullRankSolver.full_stack_of_kernel
#print axioms extend_one

end RationalBlockRank
end LeanProofs.IPRA.Analysis
