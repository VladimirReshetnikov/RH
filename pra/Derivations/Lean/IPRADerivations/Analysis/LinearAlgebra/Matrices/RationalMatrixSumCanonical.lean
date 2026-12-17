import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumCode

/-! # Equal matrix sums have identical codes

The two families can have different lengths and need not match
term by term. This permits cancellation inside one family before
passing its sum to a program that reads the matrix code. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matSub_zero_right)
open RationalFiniteSum (sum sum_well_formed)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (scalar_recode_equal)
open RationalGreedySubspaceSelection (matSum matSum_at subst_matSum)
open RationalNormalForm (normalize_fixed_point)
open RationalTableExt (table_ext sameCells sameList)
open GaussianPolynomialDeterminantTerms (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V W : PTm 2} {N K x y z s i j : PTm n}

private theorem scalar_codes (h : Γ ⊢[PRAAx] rationalEq (sum U N x) (sum V K y)) :
    Γ ⊢[PRAAx] sum U N x ≐ sum V K y :=
  (normalize_fixed_point _ (sum_well_formed U N x)).eqSymm.eqTrans
    ((scalar_recode_equal _ _ h).eqTrans (normalize_fixed_point _ (sum_well_formed V K y)))

private theorem cell_codes (h : Γ ⊢[PRAAx] matEq (matSum U N x s) (matSum V K y s) s s)
    (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (matSum U N x s) i j ≐ cell (matSum V K y s) i j := by
  have e := matEq_at h hi hj
  have a := matSum_at U N x s i j hi hj
  have b := matSum_at V K y s i j hi hj
  ipra_rw [a,b] at e using [RationalArgmin.subst_rationalEq]
  exact a.eqTrans ((scalar_codes e).eqTrans b.eqSymm)

theorem sum_code_of_matEq (h : Γ ⊢[PRAAx] matEq (matSum U N x s) (matSum V K y s) s s) :
    Γ ⊢[PRAAx] matSum U N x s ≐ matSum V K y s := by
  have cells : Γ ⊢[PRAAx] sameCells (matSum U N x s) (matSum V K y s) s s := by
    unfold sameCells sameList
    ipra_enter [hi,hj] with [h] using [subst_matEq,subst_matSum]
    exact cell_codes h hi hj
  exact table_ext _ _ _ _ _ _ cells

theorem sum_code_of_cancellation (split : Γ ⊢[PRAAx] splits U V W N x y z s)
    (cancel : Γ ⊢[PRAAx] matEq (matSum W N z s) (zeroMat s s) s s) :
    Γ ⊢[PRAAx] matSum U N x s ≐ matSum V N y s := by
  apply sum_code_of_matEq
  have e := matEq_trans (matSub_congr_matEq (matEq_refl (matSum U N x s) s s) cancel)
    (matSub_zero_right _ _ _)
  exact matEq_trans (matEq_symm e) (sum_complement split)

#print axioms sum_code_of_matEq
#print axioms sum_code_of_cancellation

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
