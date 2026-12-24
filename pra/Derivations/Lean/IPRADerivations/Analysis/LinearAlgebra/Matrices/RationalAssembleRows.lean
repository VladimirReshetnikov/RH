import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockMatrices
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # Assembling a rectangular matrix from a family of row vectors

The row extraction identity holds on the original cell codes, so it
also transports properties sensitive to the representation of a rational. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalRowLookup

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (cell_congr matEq matEqRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r m i a j : PTm n}

private def rowBody (F : PTm 2) : PTm 3 :=
  cell (inst2 F (var 0) (var 2)) zero (var 1)

def assembleRows (F : PTm 2) (r m z : PTm n) := table (rowBody F) r m z

ipra_subst assembleRows [subst_table]

theorem assembleRows_at (F : PTm 2) (z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (assembleRows F r m z) i j ≐ cell (inst2 F i z) zero j := by
  ipra_table hi hj [rowBody,subst_cell,subst_inst2]

theorem assembleRows_row_at (F : PTm 2) (z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (ha : Γ ⊢[PRAAx] lt a one) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (subMat (assembleRows F r m z) i zero one m) a j ≐
      cell (inst2 F i z) a j := by
  ipra_rw* [Order.eq_zero_of_lt_one ha] using [subst_cell]
  refine (subMat_at _ _ _ _ _ _ _ (zero_lt_succ zero) hj).eqTrans ?_
  exact (cell_congr (.eqRefl _) (add_zero i) (zero_add j)).eqTrans (assembleRows_at F z hi hj)

theorem assembleRows_row (F : PTm 2) (m z : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] matEq (subMat (assembleRows F r m z) i zero one m) (inst2 F i z) one m := by
  unfold matEq matEqRow
  ipra_enter [ha,hj] with [hi] using
    [subst_subMat,subst_assembleRows,subst_inst2,subst_rationalEq,subst_cell]
  exact rationalEq_of_eq (assembleRows_row_at F _ hi ha hj)

#print axioms subst_assembleRows
#print axioms assembleRows_at
#print axioms assembleRows_row_at
#print axioms assembleRows_row

end LeanProofs.IPRA.Analysis.RationalRowLookup
