import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # Distinguishing the selected columns of a rational matrix

A left inverse sends the basis columns to distinct columns of the
identity. Consequently equal columns in the original matrix cannot
occupy different positions in the selected list. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq_congr)
open RationalMatrixAlgebra
open RationalOrderLaws (natCode_inj)
open RationalOrthogonalBasis (absorbIdx subst_absorbIdx absorbBasis colVec subst_colVec colVec_at
  colVec_congr_matEq)
open RationalSelectedColumns (selected_at)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G W L m k i j : PTm n}

theorem eq_of_identity_columns (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (h : Γ ⊢[PRAAx] matEq (colVec (identityMat k) k i) (colVec (identityMat k) k j) k one) :
    Γ ⊢[PRAAx] i ≐ j := by
  have at_i := matEq_at h hi (show Γ ⊢[PRAAx] lt zero one from le_refl _)
  have eq := natCode_inj (rationalEq_congr
    ((colVec_at _ _ _ _ hi).eqTrans (identityMat_eqb hi hi))
    ((colVec_at _ _ _ _ hi).eqTrans (identityMat_eqb hi hj)) at_i)
  exact Common.eq_of_eqb (eq.eqSymm.eqTrans (eqb_of_eq (.eqRefl _)))

theorem eq_of_left_inverse_columns
    (left : Γ ⊢[PRAAx] matEq (matMul L W k m k) (identityMat k) k k)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (h : Γ ⊢[PRAAx] matEq (colVec W m i) (colVec W m j) m one) :
    Γ ⊢[PRAAx] i ≐ j := by
  apply eq_of_identity_columns hi hj
  exact ipra_chain matEq_trans with matEq_symm [
    ← colVec_congr_matEq left hi, ← column_mul L W k m k i hi,
    matMul_congr_right L k m one h, column_mul L W k m k j hj, colVec_congr_matEq left hj]

def pickedColumn (G W m k i : PTm n) := cell (absorbIdx G zero W m zero k) zero i

ipra_subst pickedColumn [subst_cell,subst_absorbIdx]

theorem picked_column (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hi : Γ ⊢[PRAAx] lt i (selectedRank G W m k)) :
    Γ ⊢[PRAAx] lt (pickedColumn G W m k i) k ⋏
      matEq (colVec (absorbBasis G zero W m zero k) m i)
        (colVec W m (pickedColumn G W m k i)) m one := by
  have a := selected_at (select_prefix G W m k _ gs gp (le_refl _)).andE₂ hi
  ipra_rw [zero_add i] at a using [subst_matEq,subst_colVec]
  exact a

theorem picked_column_unique (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hi : Γ ⊢[PRAAx] lt i (selectedRank G W m k))
    (hj : Γ ⊢[PRAAx] lt j (selectedRank G W m k))
    (h : Γ ⊢[PRAAx] matEq (colVec W m (pickedColumn G W m k i))
      (colVec W m (pickedColumn G W m k j)) m one) :
    Γ ⊢[PRAAx] i ≐ j :=
  eq_of_left_inverse_columns (selected_factorization G W m k gs gp).andE₂.andE₂ hi hj
    (matEq_trans (picked_column gs gp hi).andE₂
      (matEq_trans h (matEq_symm (picked_column gs gp hj).andE₂)))

#print axioms eq_of_identity_columns
#print axioms eq_of_left_inverse_columns
#print axioms picked_column
#print axioms picked_column_unique

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
