import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSelector

/-! # Stacking matrices over a rational algebra

Each block row belongs entirely to the top or bottom matrix.
The lower rows are read after subtracting the upper block count. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_at)
open RationalBlockMatrices (vcatMat subst_vcatMat subst_subMat)
open RationalBlockSchur (blk subst_blk blk_congr_matEq)
open RationalLocalDefect (matEq_subMat_vcat_top matEq_subMat_vcat_bot)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg inRegAlg_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a u w v h i j A B : PTm n}

theorem stack_top (A B w h : PTm n) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] matEq (blk (vcatMat A B (u*h) (w*h) (v*h)) i j h) (blk A i j h) h h := by
  have slice := block_of_slice (vcatMat A B (u*h) (w*h) (v*h)) zero zero h hi hj
  ipra_rw [zero_mul h,zero_add i,zero_add j] at slice using [subst_matEq,subst_blk,subst_subMat]
  exact matEq_trans (matEq_symm slice)
    (blk_congr_matEq (matEq_subMat_vcat_top A B (u*h) (w*h) (v*h)) hi hj)

theorem stack_bot (A B u h : PTm n) (hi : Γ ⊢[PRAAx] lt i w) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] matEq (blk (vcatMat A B (u*h) (w*h) (v*h)) (u+i) j h) (blk B i j h) h h := by
  have slice := block_of_slice (vcatMat A B (u*h) (w*h) (v*h)) u zero h hi hj
  ipra_rw [zero_mul h,zero_add j] at slice using [subst_matEq,subst_blk,subst_subMat]
  exact matEq_trans (matEq_symm slice)
    (blk_congr_matEq (matEq_subMat_vcat_bot A B (u*h) (w*h) (v*h)) hi hj)

theorem stack_at (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a w v h B)
    (hi : Γ ⊢[PRAAx] lt i (u+w)) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] inRegAlg E a h (blk (vcatMat A B (u*h) (w*h) (v*h)) i j h) := by
  ipra_rcases lt_or_le i u as upper | lower with [ha,hb,hi,hj]
  · exact inRegAlg_congr_matEq (matEq_symm (stack_top A B w h upper hj)) (isBlockAlgMat_at ha upper hj)
  have shift := eq_add_of_le lower
  have row : le u i :: Γ ⊢[PRAAx] lt (monus i u) w := by ipra_le! with [hi,shift]
  ipra_rw [shift] using [subst_inRegAlg,subst_blk]
  exact inRegAlg_congr_matEq (matEq_symm (stack_bot A B u h row hj)) (isBlockAlgMat_at hb row hj)

theorem stack_field (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a w v h B) :
    Γ ⊢[PRAAx] isBlockAlgMat E a (u+w) v h (vcatMat A B (u*h) (w*h) (v*h)) := by
  unfold isBlockAlgMat
  ipra_enter [hi,hj] with [ha,hb] using [subst_isBlockAlgMat,subst_inRegAlg,subst_blk,subst_vcatMat]
  exact stack_at ha hb hi hj

#print axioms stack_field

end LeanProofs.IPRA.Analysis.RationalBlockRank
