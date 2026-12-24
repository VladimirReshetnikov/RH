import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenteredColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode

/-! # Recovering an integral column from its centered word

The column agrees entrywise with the original. As a natural code it
is exactly the normalized table obtained by subtracting the zero column. -/

set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis.RationalColumnSearch

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalColumnHeight (height subst_height cell_le)
open RationalDivision (subtract_congr rationalEq_trans rationalEq_of_eq)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at integer_add integer_neg integer_zero)
open RationalMatrixAlgebra (matEq matEqRow matEq_trans matEq_symm table_code)
open RationalMatrixTraceAndProjectors (matSub subst_matSub wellFormedRect_matSub matSub_zero_right)
open RationalSignedInteger (natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X d H i : PTm n}

def canon (X d : PTm n) := matSub X (zeroMat d one) d one

ipra_subst canon [subst_matSub,subst_zeroMat]

theorem canon_eq (X d : PTm n) : Γ ⊢[PRAAx] matEq (canon X d) X d one :=
  matSub_zero_right X d one

theorem canon_integer (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] integerRect (canon X d) d one :=
  integer_add ix (integer_neg (integer_zero d one))

theorem read_index_at (ix : Γ ⊢[PRAAx] integerRect X d one)
    (h : Γ ⊢[PRAAx] le (height X d) H) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] rationalEq (cell (read d H (index X d H)) i zero) (cell X i zero) := by
  have e := (read_at H (index X d H) hi).eqTrans
    (subtract_congr (natCode_congr (index_at h hi)) (.eqRefl _))
  exact rationalEq_trans (rationalEq_of_eq e)
    (recover (integer_at ix hi (le_refl one)) (le_trans (cell_le X hi) h))

theorem read_index (ix : Γ ⊢[PRAAx] integerRect X d one)
    (h : Γ ⊢[PRAAx] le (height X d) H) :
    Γ ⊢[PRAAx] matEq (read d H (index X d H)) X d one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [ix,h] using
    [subst_read,subst_index,subst_integerRect,subst_height,subst_cell,subst_rationalEq]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell,subst_rationalEq]
  exact read_index_at ix h hi

theorem read_index_code (ix : Γ ⊢[PRAAx] integerRect X d one)
    (h : Γ ⊢[PRAAx] le (height X d) H) :
    Γ ⊢[PRAAx] read d H (index X d H) ≐ canon X d :=
  table_code (wellFormedRect_matSub _ _ _ _) (wellFormedRect_matSub _ _ _ _)
    (matEq_trans (read_index ix h) (matEq_symm (canon_eq X d)))

#print axioms canon_eq
#print axioms canon_integer
#print axioms read_index_at
#print axioms read_index
#print axioms read_index_code

end LeanProofs.IPRA.Analysis.RationalColumnSearch
