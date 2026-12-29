import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpaceSums
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowSeparation

/-! # Row-space tests for individual rows of a product

A local test on row i uses only the i-th row of the first factor.
The combined factorization is constructed by the same inner inverse
for every row, regardless of how the local tests were obtained. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (subMat_at)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAlgebra
open RationalMatrixValuation (nextRow_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B E F b r m t i j : PTm n}

def rowTests (B A b m r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ inRows (Syn.shift B)
    (nextRow (Syn.shift A) (var 0) (Syn.shift m)) (Syn.shift b) (Syn.shift m) one)

ipra_subst rowTests [Syn.shift_subst,Syn.subst_shift,subst_inRows,subst_nextRow]

theorem rowTests_at (h : Γ ⊢[PRAAx] rowTests B A b m r) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] inRows B (nextRow A i m) b m one := by
  ipra_elim h at i with [hi] using [rowTests,subst_inRows,subst_nextRow]

theorem nextRow_entry (A i : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (nextRow A i m) zero j ≐ cell A i j :=
  (subMat_at _ _ _ _ _ _ _ (zero_lt_succ zero) hj).eqTrans
    (cell_congr (.eqRefl _) (add_zero _) (zero_add _))

theorem inRows_of_tests (h : Γ ⊢[PRAAx] rowTests B A b m r) :
    Γ ⊢[PRAAx] inRows B A b m r := by
  refine factor_zero ?_
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_rowTests,subst_cell,subst_rationalEq,
    subst_matMul,subst_kernel,subst_zeroMat]
  have kill := rows_kill (rowTests_at h hi) (kernel_zero _ _ _)
  have row := matEq_trans (matEq_symm (nextRow_mul _ _ _ _ hi)) kill
  refine rationalEq_trans (rationalEq_of_eq (nextRow_entry _ _ hj).eqSymm) ?_
  refine rationalEq_trans (matEq_at row (zero_lt_succ zero) hj) (rationalEq_of_eq ?_)
  exact (zeroMat_at _ _ _ _ (zero_lt_succ zero) hj).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm

def productTests (B E F b m r t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    let v := nextRow (Syn.shift E) (var 0) (Syn.shift t)
    inRows (Syn.shift B) (matMul v (Syn.shift F) one (Syn.shift t) (Syn.shift m))
      (Syn.shift b) (Syn.shift m) one)

ipra_subst productTests [Syn.shift_subst,Syn.subst_shift,subst_inRows,subst_matMul,subst_nextRow]

theorem product_of_tests (h : Γ ⊢[PRAAx] productTests B E F b m r t) :
    Γ ⊢[PRAAx] inRows B (matMul E F r t m) b m r := by
  refine inRows_of_tests ?_
  unfold rowTests
  ipra_enter [hi] using [subst_inRows,subst_matMul,subst_nextRow]
  exact inRows_of_matEq (matEq_symm (nextRow_mul _ _ _ _ hi)) (h.allOpen.wk.impE hi)

#print axioms rowTests_at
#print axioms nextRow_entry
#print axioms inRows_of_tests
#print axioms product_of_tests

end LeanProofs.IPRA.Analysis.RationalInnerInverse
