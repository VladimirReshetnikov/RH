import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationCommutation

/-! # Squared lengths of columns permuted by an isometry

Right multiplication by the permutation matrix sends column j to the
column at the inverse index. An isometry realizing this permutation on
a family of vectors preserves their squared lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalIndependentColumns (column_mul)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (isMetricIsometry)
open RationalOrthogonalBasis (colVec colVec_at colVec_congr_matEq subst_colVec)
open RationalPermutationSum (permutes subst_permutes)
open RationalPositiveDefiniteInverse (quadForm)
open private quadForm_isometry quadForm_congr_vec lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q : PTm 2} {G U W m N z j : PTm n}

theorem mul_right_column (W m : PTm n) (perm : Γ ⊢[PRAAx] permutes p q N z)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (colVec (matMul W (matrix p N z) m N N) m j)
      (colVec W m (inst2 q j z)) m one := by
  unfold matEq matEqRow
  ipra_enter [hi,ht] with [perm,hj] using [subst_permutes,subst_rationalEq,subst_cell,
    subst_colVec,subst_matMul,subst_matrix,subst_inst2]
  ipra_rw [lt_one_eq_zero ht] using [subst_rationalEq,subst_cell]
  exact rationalEq_trans (rationalEq_of_eq (colVec_at _ _ _ _ hi))
    (rationalEq_trans (mul_right_at _ perm hi hj) (rationalEq_of_eq (colVec_at _ _ _ _ hi).eqSymm))

theorem column_action (perm : Γ ⊢[PRAAx] permutes p q N z)
    (h : Γ ⊢[PRAAx] matEq (matMul U W m m N) (matMul W (matrix p N z) m N N) m N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul U (colVec W m j) m m one) (colVec W m (inst2 q j z)) m one :=
  matEq_trans (column_mul U W m m N j hj)
    (matEq_trans (colVec_congr_matEq h hj) (mul_right_column W m perm hj))

theorem column_length (perm : Γ ⊢[PRAAx] permutes p q N z)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G U m)
    (h : Γ ⊢[PRAAx] matEq (matMul U W m m N) (matMul W (matrix p N z) m N N) m N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (quadForm G (colVec W m j) m) (quadForm G (colVec W m (inst2 q j z)) m) :=
  rationalEq_trans (rationalEq_symm (quadForm_isometry (v := colVec W m j) iso))
    (quadForm_congr_vec (column_action perm h hj))

#print axioms mul_right_column
#print axioms column_action
#print axioms column_length

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
