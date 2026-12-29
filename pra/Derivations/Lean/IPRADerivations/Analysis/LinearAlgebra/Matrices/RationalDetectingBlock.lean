import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPivotLeft
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNonzeroBlockColumn

/-! # Selecting an invertible block of a nonzero field matrix

First find a nonzero block column. The field pivot scan in that
column then supplies the row and a right inverse of the block.
All three witnesses depend only on the original matrix and its sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalDetectingBlock

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isBlockAlgMat
  firstBlockPivot subst_firstBlockPivot firstBlockPivot_le firstBlockPivot_lt_nonzero)
open RationalBlockRank (pivot_zero selected_block)
open RationalBlockSchur (blk subst_blk)
open RationalBlockTriangular (zeroMat)
open RationalLocalDefect (subMat_congr_args)
open RationalMatrixAlgebra
open RationalNonzeroBlockColumn (chosen subst_chosen index_lt subst_index chosen_nonzero chosen_block)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u h P m : PTm n}

def col (P m h : PTm n) := RationalNonzeroBlockColumn.index P m m h
def row (P m h : PTm n) := firstBlockPivot (chosen P m m h) m h
def invBlock (P m h : PTm n) := ratInv (blk (chosen P m m h) (row P m h) zero h) h

ipra_subst col [subst_index]
ipra_subst row [subst_firstBlockPivot,subst_chosen]
ipra_subst invBlock [subst_ratInv,subst_blk,subst_chosen,subst_row]

theorem detects (field : Γ ⊢[PRAAx] isRatField E u h)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h P)
    (live : Γ ⊢[PRAAx] neg (matEq P (zeroMat (m*h) (m*h)) (m*h) (m*h))) :
    Γ ⊢[PRAAx] lt (row P m h) m ⋏ lt (col P m h) m ⋏
      matEq (matMul (blk P (row P m h) (col P m h) h) (invBlock P m h) h h h)
        (identityMat h) h h := by
  let Y := chosen P m m h
  let i := row P m h
  have hy := chosen_block (isRatField_comm field).andE₁ mem live
  have hi : Γ ⊢[PRAAx] lt i m := by
    ipra_rcases lt_or_eq_of_le (firstBlockPivot_le Y m h) as hit | miss with [field,hy,live]
    · exact hit
    exact .botE _ ((chosen_nonzero live).impE (pivot_zero field hy miss))
  have hj := index_lt live
  have eq : Γ ⊢[PRAAx] matEq (blk Y i zero h) (blk P i (col P m h) h) h h :=
    matEq_trans (matEq_of_eq (subMat_congr_args (.eqRefl Y) (.eqRefl (i*h)) (zero_mul h)
      (.eqRefl h) (.eqRefl h))) (selected_block P h hi hj)
  have nz := firstBlockPivot_lt_nonzero Y m h hi
  exact .andI hi (.andI hj (matEq_trans
    (matMul_congr_left (invBlock P m h) h h h (matEq_symm eq))
    (ratInv_mul_right (blk Y i zero h) h nz)))

#print axioms subst_col
#print axioms subst_row
#print axioms subst_invBlock
#print axioms detects

end LeanProofs.IPRA.Analysis.RationalDetectingBlock
