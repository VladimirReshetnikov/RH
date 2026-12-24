import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular

/-! # Columns annihilated by a rational matrix

Each entry of the product is a canonical code, so equality of the
product to zero gives exact zero codes. In an identity row this also
gives a zero in the recoded input column. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalKernelColumn

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMatrixAlgebra
open RationalBlockTriangular (zeroMat zeroMat_at)
open RationalArithmetic (recode subst_recode subst_multiply recode_guard)
open RationalAlgebra (multiply_congr)
open RationalNormalForm (wellFormed normalize_fixed_point)
open RationalDivision (recode_eq_of_rationalEq multiply_one_left multiply_zero_left)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X M N K i j : PTm n}

def column : PTm 2 := recode (cell (fstT (var 1)) (var 0) (sndT (var 1)))

theorem column_at (X j i : PTm n) :
    Γ ⊢[PRAAx] inst2 column i (pairT X j) ≐ recode (cell X i j) := by
  ipra_eval [column,subst_recode,subst_cell]

theorem column_guard (X j i : PTm n) :
    Γ ⊢[PRAAx] wellFormed (inst2 column i (pairT X j)) :=
  wellFormed_congr (column_at X j i) (recode_guard _)

theorem entry_zero (h : Γ ⊢[PRAAx] matEq (matMul A X M N K) (zeroMat M K) M K)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (matMul A X M N K) i j ≐ scalarZero := by
  have left := wellFormedRect_at (wellFormedRect_matMul A X M N K) hi hj
  have right := zeroMat_at M K i j hi hj
  have wf := wellFormed_congr right wellFormed_scalarZero
  exact (normalize_fixed_point _ left).eqSymm.eqTrans
    ((recode_eq_of_rationalEq (matEq_at h hi hj)).eqTrans
      ((normalize_fixed_point _ wf).eqTrans right))

theorem identity_row (h : Γ ⊢[PRAAx] matEq (matMul A X N N K) (zeroMat N K) N K)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j K)
    (diag : Γ ⊢[PRAAx] cell A i i ≐ scalarOne)
    (off : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      cell (Syn.shift A) (Syn.shift i) (var 0) ≐ scalarZero)) :
    Γ ⊢[PRAAx] inst2 column i (pairT X j) ≐ scalarZero := by
  have hit := (multiply_congr diag (.eqRefl (cell X i j))).eqTrans (multiply_one_left _)
  refine (column_at X j i).eqTrans (hit.eqSymm.eqTrans
    (Prf.eqTrans (matMul_cell_single hi hj hi ?_).eqSymm (entry_zero h hi hj)))
  ipra_enter [hk,ne] using [subst_cell,subst_multiply,subst_scalarZero]
  exact (multiply_congr ((off.allOpen.wk.wk.impE hk).impE ne) (.eqRefl _)).eqTrans
    (multiply_zero_left _)

#print axioms column_at
#print axioms column_guard
#print axioms entry_zero
#print axioms identity_row

end LeanProofs.IPRA.Analysis.RationalKernelColumn
