import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Recover a regular block matrix from its unit columns

For a basis starting with the algebra unit, column jh of A contains
the coordinates of every regular block in block column j. Equality
on these columns determines a rectangular matrix of regular blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant

open_ipra
open RationalBlockMatrices (subMat subst_subMat)
open RationalBlockSchur (blk subst_blk matEq_of_blk)
open RationalLocalDefect (matEq_subMat matEq_subMat_cols matEq_nested_subMat subMat_congr_args)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol matMul_stdCol algCoords regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a u v h A B i j : PTm n}

def unitBlockColumn (A u v h i j : PTm n) :=
  subMat (matMul A (stdCol (v*h) (j*h)) (u*h) (v*h) one) (i*h) zero h one

ipra_subst unitBlockColumn [subst_subMat,subst_matMul,subst_stdCol]

def sameUnitBlockColumns (A B u v h : PTm n) :=
  let s := fun t : PTm n => Syn.shift (Syn.shift t)
  Fm.all (lt (var 0) (Syn.shift u) ⟶ Fm.all (lt (var 0) (s v) ⟶
    matEq (unitBlockColumn (s A) (s u) (s v) (s h) (var 1) (var 0))
      (unitBlockColumn (s B) (s u) (s v) (s h) (var 1) (var 0)) (s h) one))

ipra_subst sameUnitBlockColumns [subst_matEq,subst_unitBlockColumn]

theorem sameUnitBlockColumns_at (cols : Γ ⊢[PRAAx] sameUnitBlockColumns A B u v h)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] matEq (unitBlockColumn A u v h i j) (unitBlockColumn B u v h i j) h one := by
  ipra_elim cols at i with [hi] using [sameUnitBlockColumns,subst_matEq,subst_unitBlockColumn]
    at j with [hj] using [subst_matEq,subst_unitBlockColumn,subst_up_shift,Syn.subst_inst_shift]

theorem unitBlockColumn_coords (A : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] matEq (algCoords (blk A i j h) a h) (unitBlockColumn A u v h i j) h one := by
  have rows : Γ ⊢[PRAAx] le (i*h+h) (u*h) := Order.mul_add_le_mul_of_lt hi
  have col := Order.mul_lt_mul_right hh hj
  have single : Γ ⊢[PRAAx] le (zero+one) one := Order.le_of_eq (zero_add one)
  have first := matEq_subMat rows single (matMul_stdCol A (u*h) (v*h) (j*h) col)
  have slice := matEq_nested_subMat A zero (j*h) (u*h) one (i*h) zero h one rows single
  have offset := subMat_congr_args (.eqRefl A) (zero_add (i*h)) (add_zero (j*h))
    (.eqRefl h) (.eqRefl one) (Γ := Γ)
  exact ipra_chain matEq_trans with matEq_symm [
    matMul_congr_right (blk A i j h) h h one unit,
    matMul_stdCol (blk A i j h) h h zero hh,
    matEq_subMat_cols A (i*h) (j*h) h h zero one (le_trans single hh) (add_zero _),
    ← matEq_of_eq offset, ← slice, ← first]

theorem matEq_of_unit_block_columns
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B)
    (cols : Γ ⊢[PRAAx] sameUnitBlockColumns A B u v h) :
    Γ ⊢[PRAAx] matEq A B (u*h) (v*h) := by
  apply matEq_of_blk
  ipra_enter [hi,hj] with [hh,unit,ha,hb,cols] using [subst_matEq,subst_blk,subst_isBlockAlgMat,
    subst_stdCol,subst_sameUnitBlockColumns]
  have coords := matEq_trans (unitBlockColumn_coords _ hh unit hi hj)
    (matEq_trans (sameUnitBlockColumns_at cols hi hj) (matEq_symm (unitBlockColumn_coords _ hh unit hi hj)))
  exact matEq_trans (isBlockAlgMat_at ha hi hj) (matEq_trans
    (regRep_congr_matEq coords) (matEq_symm (isBlockAlgMat_at hb hi hj)))

#print axioms subst_unitBlockColumn
#print axioms subst_sameUnitBlockColumns
#print axioms sameUnitBlockColumns_at
#print axioms unitBlockColumn_coords
#print axioms matEq_of_unit_block_columns

end LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant
