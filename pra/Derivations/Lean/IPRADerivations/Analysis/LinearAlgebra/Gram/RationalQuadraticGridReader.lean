import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticRead

/-! # Quadratic coordinates of a rectangular rational matrix

A rational map respecting the companion on each pair of coordinates is
determined by its even columns. We can read those columns either as
quadratic coefficient rows or directly from their integral numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalBlockSchur (blk blk_at blk_congr_matEq)
open RationalCyclicAction (commutes)
open RationalIntegerNormalization (normalize)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric blk_mul_blockMetric_left
  blk_mul_blockMetric_right colOfMat subst_colOfMat colOfMat_at)
open RationalSupMetric (subst_numeratorOf)
open RationalTwoByTwo (low high)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A t M N r c : PTm n}

def respectsCompanion (A t M N : PTm n) :=
  matEq (matMul (blockMetric (companion t) M two) A (M*two) (M*two) (N*two))
    (matMul A (blockMetric (companion t) N two) (M*two) (N*two) (N*two)) (M*two) (N*two)

ipra_subst respectsCompanion [subst_matEq,subst_matMul,subst_blockMetric,subst_companion]

theorem companion_at (h : Γ ⊢[PRAAx] respectsCompanion A t M N)
    (hr : Γ ⊢[PRAAx] lt r M) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] commutes (companion t) (blk A r c two) two :=
  matEq_trans (matEq_symm (blk_mul_blockMetric_left _ _ _ _ _ _ _ hr hc))
    (matEq_trans (blk_congr_matEq h hr hc) (blk_mul_blockMetric_right _ _ _ _ _ _ _ hr hc))

theorem action_of_pair (v : QT n) (h : Γ ⊢[PRAAx] respectsCompanion A t M N)
    (hr : Γ ⊢[PRAAx] lt r M) (hc : Γ ⊢[PRAAx] lt c N)
    (re : Γ ⊢[PRAAx] rationalEq (cell A (r*two) (c*two)) (normalize v.re one))
    (im : Γ ⊢[PRAAx] rationalEq (cell A (r*two+one) (c*two)) (normalize v.im one)) :
    Γ ⊢[PRAAx] matEq (blk A r c two) (normAction (-ZT.ofNat t) (ZT.ofNat one) v) two two := by
  apply normAction_of_first (companion_at h hr hc)
  · exact rationalEq_congr ((blk_at A r c two zero zero low low).eqTrans
      (cell_congr (.eqRefl _) (add_zero _) (add_zero _))).eqSymm (.eqRefl _) re
  · exact rationalEq_congr ((blk_at A r c two one zero high low).eqTrans
      (cell_congr (.eqRefl _) (.eqRefl _) (add_zero _))).eqSymm (.eqRefl _) im

/-- The row index s is independent of the column c. This also handles
a column selected from a larger family of coefficient rows. -/
theorem action_of_column (P : QBody) (x s : PTm n) (h : Γ ⊢[PRAAx] respectsCompanion A t M N)
    (hr : Γ ⊢[PRAAx] lt r M) (hc : Γ ⊢[PRAAx] lt c N)
    (col : Γ ⊢[PRAAx] matEq (colOfMat A (c*two) (M*two)) (P.rowVector M x s) (M*two) one) :
    Γ ⊢[PRAAx] matEq (blk A r c two)
      (normAction (-ZT.ofNat t) (ZT.ofNat one) (P.cell s r x)) two two := by
  have a := Order.mul_lt_mul_right Common.one_le_two hr
  have b := Order.mul_add_lt_mul hr high
  have row := P.row_vector_at M x s r hr
  exact action_of_pair _ h hr hc
    (rationalEq_congr (colOfMat_at _ _ _ _ a) row.andE₁ (matEq_at col a (le_refl one)))
    (rationalEq_congr (colOfMat_at _ _ _ _ b) row.andE₂ (matEq_at col b (le_refl one)))

def evenColumns (P : QBody) (A M N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
      matEq (colOfMat (Syn.shift A) (var 0*two) (Syn.shift M*two))
        (P.rowVector (Syn.shift M) (Syn.shift x) (var 0)) (Syn.shift M*two) one)

ipra_subst evenColumns [subst_matEq,subst_colOfMat,QBody.subst_rowVector]

theorem even_column_at {P : QBody} {x : PTm n}
    (cols : Γ ⊢[PRAAx] evenColumns P A M N x) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] matEq (colOfMat A (c*two) (M*two)) (P.rowVector M x c) (M*two) one := by
  ipra_elim cols at c with [hc] using [evenColumns,subst_matEq,subst_colOfMat,QBody.subst_rowVector]

/-- A full grid from the even columns of a rational operator. -/
theorem action_of_columns (P : QBody) (x : PTm n) (h : Γ ⊢[PRAAx] respectsCompanion A t M N)
    (cols : Γ ⊢[PRAAx] evenColumns P A M N x) :
    Γ ⊢[PRAAx] actionGrid P.transpose (-ZT.ofNat t) (ZT.ofNat one) A x M N := by
  unfold actionGrid actionRow
  ipra_enter [hr,hc] with [h,cols] using [subst_respectsCompanion,subst_actionEntry,
    liftZ,ZT.subst_neg,ZT.subst_ofNat,subst_evenColumns]
  ipra_scope [i,j] sh _
  have col := even_column_at cols hc
  unfold actionEntry
  exact matEq_trans (action_of_column P (sh x) j h hr hc col)
    (matEq_of_eq (normAction_congr _ _ (P.transpose_at j i (sh x))).eqSymm)

/-- Read one pair per block, in matrix order. -/
def readMatrix : QBody :=
  QBody.bundle (k := 1) (readPair (cell (var 2) (var 1*two) (var 0*two))
    (cell (var 2) (var 1*two+one) (var 0*two)))

theorem readMatrix_at (A r c : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (readMatrix.cell r c A)
      (readPair (cell A (r*two) (c*two)) (cell A (r*two+one) (c*two))) := by
  have h := QBody.bundle_at (Γ := Γ) (k := 1) (readPair (cell (var 2) (var 1*two) (var 0*two))
    (cell (var 2) (var 1*two+one) (var 0*two))) c ![r,A]
  simp only [readPair,subst_numeratorOf,subst_cell,PTm.subst_add,PTm.subst_mul,
    two,one,PTm.subst_succ,PTm.subst_zero] at h
  exact h

theorem action_of_integer (h : Γ ⊢[PRAAx] respectsCompanion A t M N)
    (int : Γ ⊢[PRAAx] integerRect A (M*two) (N*two)) :
    Γ ⊢[PRAAx] actionGrid readMatrix (-ZT.ofNat t) (ZT.ofNat one) A A M N := by
  unfold actionGrid actionRow
  ipra_enter [hr,hc] with [h,int] using [subst_respectsCompanion,subst_integerRect,
    subst_actionEntry,liftZ,ZT.subst_neg,ZT.subst_ofNat]
  ipra_scope [i,j] sh Δ shifting [A]
  have b := Order.mul_lt_mul_right Common.one_le_two hc
  have col := (readPair_iff (readMatrix.cell i j A')
    (integer_at int (Order.mul_lt_mul_right Common.one_le_two hr) b)
    (integer_at int (Order.mul_add_lt_mul hr high) b)).iffMp
      (QBody.qt_symm (readMatrix_at A' i j))
  exact action_of_pair (readMatrix.cell i j A') h hr hc col.andE₁ col.andE₂

#print axioms companion_at
#print axioms action_of_pair
#print axioms action_of_column
#print axioms subst_evenColumns
#print axioms even_column_at
#print axioms action_of_columns
#print axioms readMatrix_at
#print axioms action_of_integer

end LeanProofs.IPRA.Analysis.RationalQuadratic
