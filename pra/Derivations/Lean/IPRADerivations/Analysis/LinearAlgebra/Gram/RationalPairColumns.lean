import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # The opposite block in a Hermitian pair

A rational scalar commutes with the involution on coordinates.
The formula only needs the algebra law and the blockwise Hermitian
condition, even when the trace form is singular. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockHermitian)
open RationalBlockSchur (blk subst_blk)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg isStarAlg regRep algCoords algStar subst_regRep
  subst_algCoords subst_algStar regRep_scale regRep_congr_matEq algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C v h B i j s u N : PTm n}

theorem opposite_block (herm : Γ ⊢[PRAAx] isBlockHermitian E a C v h B)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] matEq (blk B j i h)
      (regRep E h (algStar C h (algCoords (blk B i j h) a h))) h h := by
  have row := herm.andE₂.allE j
  simp only [Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_blk, subst_regRep,
    subst_algStar, subst_algCoords, Syn.subst_var, subst_up_shift,
    Syn.inst_zero, Syn.subst_inst_shift] at row
  ipra_elim (row.impE hj) at i with [hi] using [subst_matEq,subst_blk,subst_regRep,
    subst_algStar,subst_algCoords]

theorem opposite_scaled (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian E a C v h B)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j v)
    (xy : Γ ⊢[PRAAx] matEq (blk B i j h) (scaleMat s (regRep E h u) h h) h h) :
    Γ ⊢[PRAAx] matEq (blk B j i h) (scaleMat s (regRep E h (algStar C h u)) h h) h h := by
  have rep := matEq_trans xy (matEq_symm (regRep_scale s E h u))
  have coord := matEq_trans (matMul_congr_left a h h one rep) (algCoords_regRep E a h _ alg)
  have conj := matEq_trans (matMul_congr_right C h h one coord) (scaleMat_mul_left s C u h h one)
  exact matEq_trans (opposite_block herm hi hj)
    (matEq_trans (regRep_congr_matEq conj) (regRep_scale s E h _))

theorem lower_left (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian E a C two h B)
    (xy : Γ ⊢[PRAAx] matEq (blk B zero one h) (scaleMat (natCode N) (regRep E h u) h h) h h) :
    Γ ⊢[PRAAx] matEq (blk B one zero h) (scaleMat (natCode N) (regRep E h (algStar C h u)) h h) h h :=
  opposite_scaled star.andE₁.andE₁ herm (Order.lt_succ_of_le (zero_le one))
    (Order.lt_succ_of_le (le_refl one)) xy

#print axioms opposite_scaled
#print axioms lower_left

end LeanProofs.IPRA.Analysis.RationalSelectedTests
