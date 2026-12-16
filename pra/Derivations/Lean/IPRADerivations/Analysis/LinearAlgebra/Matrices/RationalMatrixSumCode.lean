import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumSplit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt

/-! # Entrywise equivalent summands give identical matrix sum codes

The scalar sum normalizes the rational entries, and the table
constructor fixes both the row lengths and the number of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixAlgebra (matEq_at)
open RationalGreedySubspaceSelection (matSum matSum_at subst_matSum)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalTableExt (table_ext sameCells sameList)
open RationalFiniteSum (sum_ext termwiseEq subst_term)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open GaussianPolynomialDeterminantTerms (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V : PTm 2} {N x y s i j : PTm n}

private theorem sum_cell_eq (h : Γ ⊢[PRAAx] agrees U V N x y s)
    (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (matSum U N x s) i j ≐ cell (matSum V N y s) i j := by
  refine (matSum_at _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (matSum_at _ _ _ _ _ _ hi hj).eqSymm)
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hk] with [hi,hj,h] using [subst_agrees,subst_term,subst_rationalEq]
  refine rationalEq_trans (rationalEq_of_eq (matSumCellBody_at _ _ _ _ _)) ?_
  exact rationalEq_trans (matEq_at (agrees_at h hk) hi hj)
    (rationalEq_of_eq (matSumCellBody_at _ _ _ _ _).eqSymm)

theorem sum_code_eq (h : Γ ⊢[PRAAx] agrees U V N x y s) :
    Γ ⊢[PRAAx] matSum U N x s ≐ matSum V N y s := by
  have cells : Γ ⊢[PRAAx] sameCells (matSum U N x s) (matSum V N y s) s s := by
    unfold sameCells sameList
    ipra_enter [hi,hj] with [h] using [subst_agrees,subst_matSum]
    exact sum_cell_eq h hi hj
  exact table_ext _ _ _ _ _ _ cells

#print axioms sum_code_eq

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
