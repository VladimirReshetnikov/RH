import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnList

/-! # Assemble solutions of a list of difference equations -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalColumnList

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans subtract_congr)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)
open RationalOrthogonalBasis (colVec subst_colVec colVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D : PTm 2} {i j x y z b N p : PTm n}
open RationalLocalDefect (matMul_subMat_cols)

variable {P : PTm n} {E : PTm 2}

def solves (E D : PTm 2) (P p b N z x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (Syn.shift P) (inst2 E (var 0) (Syn.shift z)) (Syn.shift p) (Syn.shift b) one)
      (matSub (inst2 D (var 0) (Syn.shift x)) (inst2 D (var 0) (Syn.shift y)) (Syn.shift p) one)
      (Syn.shift p) one)

ipra_subst solves [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_matSub]

theorem product (E : PTm 2) (P p b z : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (colVec (matMul P (pack E b N z) p b N) p j)
      (matMul P (inst2 E j z) p b one) p one := by
  have e : Γ ⊢[PRAAx] le (j+one) N := by ipra_le! with [hj]
  exact matEq_trans (matEq_symm (matMul_subMat_cols P _ p b j one N e))
    (matMul_congr_right P p b one (column E b z hj))

private theorem image_at (h : Γ ⊢[PRAAx] solves E D P p b N z x y)
    (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul P (pack E b N z) p b N) i j)
      (cell (matSub (pack D p N x) (pack D p N y) p N) i j) := by
  have sol : Γ ⊢[PRAAx] matEq (matMul P (inst2 E j z) p b one)
      (matSub (inst2 D j x) (inst2 D j y) p one) p one := by
    ipra_elim h at j with [hj] using [solves,subst_matEq,subst_matMul,subst_matSub]
  have ho : Γ ⊢[PRAAx] lt zero one := le_refl one
  refine rationalEq_trans (rationalEq_of_eq (colVec_at _ p j i hi).eqSymm)
    (rationalEq_trans (matEq_at (matEq_trans (product E P p b z hj) sol) hi ho) ?_)
  exact rationalEq_of_eq ((matSub_at _ _ p one i zero hi ho).eqTrans
    ((matSub_at _ _ p N i j hi hj).eqTrans
      (subtract_congr (read D x hi hj) (read D y hi hj))).eqSymm)

theorem image (h : Γ ⊢[PRAAx] solves E D P p b N z x y) :
    Γ ⊢[PRAAx] matEq (matMul P (pack E b N z) p b N)
      (matSub (pack D p N x) (pack D p N y) p N) p N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_rationalEq,subst_solves,subst_pack,
    subst_matMul,subst_matSub]
  exact image_at h hi hj

#print axioms image

end LeanProofs.IPRA.Analysis.RationalColumnList
