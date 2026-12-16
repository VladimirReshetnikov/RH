import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockStack

/-! # Horizontal concatenation over a rational algebra -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_at)
open RationalBlockMatrices (hcatMat subst_hcatMat subst_subMat)
open RationalBlockSchur (blk subst_blk blk_congr_matEq)
open RationalLocalDefect (matEq_subMat_hcat_left matEq_subMat_hcat_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg inRegAlg_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a u w v h i j A B : PTm n}

namespace RationalBlockRank

theorem hcat_left (A B w h : PTm n) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] matEq (blk (hcatMat A B (u*h) (v*h) (w*h)) i j h) (blk A i j h) h h := by
  have slice := block_of_slice (hcatMat A B (u*h) (v*h) (w*h)) zero zero h hi hj
  ipra_rw [zero_mul h,zero_add i,zero_add j] at slice using [subst_matEq,subst_blk,subst_subMat]
  exact matEq_trans (matEq_symm slice)
    (blk_congr_matEq (matEq_subMat_hcat_left A B (u*h) (v*h) (w*h)) hi hj)

theorem hcat_right (A B v h : PTm n) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j w) :
    Γ ⊢[PRAAx] matEq (blk (hcatMat A B (u*h) (v*h) (w*h)) i (v+j) h) (blk B i j h) h h := by
  have slice := block_of_slice (hcatMat A B (u*h) (v*h) (w*h)) zero v h hi hj
  ipra_rw [zero_mul h,zero_add i] at slice using [subst_matEq,subst_blk,subst_subMat]
  exact matEq_trans (matEq_symm slice)
    (blk_congr_matEq (matEq_subMat_hcat_right A B (u*h) (v*h) (w*h)) hi hj)

theorem hcat_at (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u w h B)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j (v+w)) :
    Γ ⊢[PRAAx] inRegAlg E a h (blk (hcatMat A B (u*h) (v*h) (w*h)) i j h) := by
  ipra_rcases lt_or_le j v as left | right with [ha,hb,hi,hj]
  · exact inRegAlg_congr_matEq (matEq_symm (hcat_left A B w h hi left)) (isBlockAlgMat_at ha hi left)
  have shift := eq_add_of_le right
  have col : le v j :: Γ ⊢[PRAAx] lt (monus j v) w := by ipra_le! with [hj,shift]
  ipra_rw [shift] using [subst_inRegAlg,subst_blk]
  exact inRegAlg_congr_matEq (matEq_symm (hcat_right A B v h hi col)) (isBlockAlgMat_at hb hi col)

theorem hcat_field (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u w h B) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u (v+w) h (hcatMat A B (u*h) (v*h) (w*h)) := by
  unfold isBlockAlgMat
  ipra_enter [hi,hj] with [ha,hb] using [subst_isBlockAlgMat,subst_inRegAlg,subst_blk,subst_hcatMat]
  exact hcat_at ha hb hi hj

#print axioms hcat_field

end RationalBlockRank

end LeanProofs.IPRA.Analysis
