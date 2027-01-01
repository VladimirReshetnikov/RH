import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockCount
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldKernelProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNonzeroBlockColumn

/-! # Choosing a row outside a field row span

Project the candidate rows onto the kernel of the current matrix.
If every row vanished, the candidate matrix would factor through the
current row count. A larger pivot count therefore guarantees a hit. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isBlockAlgMat
  subst_isBlockAlgMat isBlockAlgMat_matMul)
open RationalBlockProjection (transpose_row)
open RationalBlockTriangular (zeroMat transpose_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matEq_of_matSub_zero matMul_sub_right)
open RationalMatrixTranspose (transpose_matMul transpose_congr_matEq matEq_of_transpose)
open RationalNonzeroBlockColumn (index subst_index index_lt chosen_nonzero)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A B r N s m j : PTm n}

def takeRow (B s N m j : PTm n) :=
  matMul (rowSelector s m j) B m (s*m) (N*m)

def nextRow (A B r s N m : PTm n) :=
  let Y := matMul B (projection A r N m) (s*m) (N*m) (N*m)
  index (transpose Y (s*m) (N*m)) N s m

ipra_subst takeRow [subst_matMul,subst_rowSelector]
ipra_subst nextRow [subst_index,subst_transpose,subst_matMul,subst_projection]

theorem takeRow_field (alg : Γ ⊢[PRAAx] isRatAlg E a m)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a s N m B) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] isBlockAlgMat E a one N m (takeRow B s N m j) := by
  have row := isBlockAlgMat_matMul alg (row_in_field alg hj) hb
  ipra_rw [one_mul m] at row using [subst_isBlockAlgMat,subst_matMul]
  exact row

theorem outside (hm : Γ ⊢[PRAAx] le one m) (field : Γ ⊢[PRAAx] isRatField E a m)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a r N m A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a s N m B)
    (room : Γ ⊢[PRAAx] lt r (count B s N m)) :
    Γ ⊢[PRAAx] neg (matEq (matMul B (projection A r N m) (s*m) (N*m) (N*m))
      (zeroMat (s*m) (N*m)) (s*m) (N*m)) := by
  let C := fstT (scan A r N m N)
  have hc := (invariant field ha (le_refl N)).andE₁
  have bc := isBlockAlgMat_matMul (isRatField_comm field).andE₁ hb hc
  ipra_enter [gone] with [hm,field,hb,room,bc]
  have eq := matEq_of_matSub_zero (matEq_trans
    (matEq_symm (matMul_sub_right B (identityMat (N*m)) (matMul C A (N*m) (r*m) (N*m))
      (s*m) (N*m) (N*m))) gone)
  have factor := ipra_chain matEq_trans [matMul_assoc B C A (s*m) (N*m) (r*m) (N*m),
    matEq_symm eq,matMul_id_right B (s*m) (N*m)]
  exact le_lt_absurd _ (le_trans (count_of_factor hm field bc hb factor)
    (count_dimensions hm field bc).andE₂) room

theorem next_row (hm : Γ ⊢[PRAAx] le one m) (field : Γ ⊢[PRAAx] isRatField E a m)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a r N m A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a s N m B)
    (room : Γ ⊢[PRAAx] lt r (count B s N m)) :
    let j := nextRow A B r s N m
    let Z := matMul (takeRow B s N m j) (projection A r N m) m (N*m) (N*m)
    Γ ⊢[PRAAx] lt j s ⋏ neg (matEq Z (zeroMat m (N*m)) m (N*m)) := by
  intro j Z
  let P := projection A r N m
  let Y := matMul B P (s*m) (N*m) (N*m)
  have nz : Γ ⊢[PRAAx] neg (matEq (transpose Y (s*m) (N*m))
      (zeroMat (N*m) (s*m)) (N*m) (s*m)) := by
    have live := outside hm field ha hb room
    ipra_enter [nil] with [live]
    exact live.impE (matEq_of_transpose (matEq_trans nil (matEq_symm (transpose_zeroMat _ _))))
  have hj : Γ ⊢[PRAAx] lt j s := index_lt nz
  refine .andI hj ?_
  have e : Γ ⊢[PRAAx] matEq (transpose Z m (N*m))
      (RationalNonzeroBlockColumn.chosen (transpose Y (s*m) (N*m)) N s m) (N*m) m := by
    exact ipra_chain matEq_trans [
      transpose_congr_matEq (matMul_assoc (rowSelector s m j) B P m (s*m) (N*m) (N*m)),
      transpose_matMul (rowSelector s m j) Y m (s*m) (N*m),
      matMul_congr_right _ _ _ _ (transpose_row m hj)]
  have live := chosen_nonzero nz
  ipra_enter [nil] with [e,live]
  exact live.impE (ipra_chain matEq_trans [
    matEq_symm e,transpose_congr_matEq nil,transpose_zeroMat _ _])

#print axioms takeRow_field
#print axioms outside
#print axioms next_row

end LeanProofs.IPRA.Analysis.RationalBlockRank
