import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorRegular

/-! # Factor a column of a Kronecker product as a tensor of vectors -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalKroneckerProduct (matKron subst_matKron matKron_at matKron_congr_matEq
  kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (subMat_full)
open RationalStarAlgebraTraceForm (regRep colOfMat subst_colOfMat colOfMat_at regRep_congr_matEq)
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {h k i j m p : PTm n}

theorem tensor_column_at (X Y : PTm n) (hi : Γ ⊢[PRAAx] lt i (h*k))
    (hj : Γ ⊢[PRAAx] lt j (m*p)) :
    Γ ⊢[PRAAx] cell (colOfMat (matKron X Y m h p k) i (m*p)) j zero ≐
      cell (matKron (colOfMat X (quo i k) m) (colOfMat Y (rem i k) p) m one p one) j zero := by
  have hz : Γ ⊢[PRAAx] lt zero (one*one) := Common.one_le_mul _ _ (le_refl one) (le_refl one)
  refine (colOfMat_at _ _ _ _ hj).eqTrans ((matKron_at _ _ _ _ _ _ _ _ hj hi).eqTrans
    (Prf.eqTrans ?_ (matKron_at _ _ _ _ _ _ _ _ hj hz).eqSymm))
  apply multiply_congr
  · ipra_rw [quo_zero one] using [subst_cell]
    exact (colOfMat_at _ _ _ _ (kron_quo_lt hj)).eqSymm
  · ipra_rw [rem_zero one] using [subst_cell]
    exact (colOfMat_at _ _ _ _ (div_mod_at (lt_factor_right hj)).andE₂).eqSymm

theorem tensor_column (X Y m p : PTm n) (hi : Γ ⊢[PRAAx] lt i (h*k)) :
    Γ ⊢[PRAAx] matEq (colOfMat (matKron X Y m h p k) i (m*p))
      (matKron (colOfMat X (quo i k) m) (colOfMat Y (rem i k) p) m one p one) (m*p) one := by
  unfold matEq matEqRow
  ipra_enter [hj,hz] with [hi] using [subst_cell,subst_rationalEq,subst_matKron,subst_colOfMat,
    subst_ap2]
  ipra_rw [lt_one_eq_zero hz] using [subst_rationalEq,subst_cell]
  exact rationalEq_of_eq (tensor_column_at _ _ hi hj)

theorem tensor_vectors {x x' y y' : PTm n} (l : Γ ⊢[PRAAx] matEq x x' h one)
    (r : Γ ⊢[PRAAx] matEq y y' k one) :
    Γ ⊢[PRAAx] matEq (matKron x y h one k one) (matKron x' y' h one k one) (h*k) one := by
  have eq := matKron_congr_matEq l r
  ipra_rw [Common.mul_one_right (one : PTm n)] at eq using [subst_matEq]
  exact eq

/-- Read only column zero of the square tensor table. -/
def simpleTensor (x y h k : PTm n) :=
  colOfMat (matKron x y h h k k) zero (h*k)

ipra_subst simpleTensor [subst_colOfMat,subst_matKron]

private theorem first_column (x h : PTm n) {j : PTm n} (hj : Γ ⊢[PRAAx] j ≐ zero) :
    Γ ⊢[PRAAx] matEq (colOfMat x j h) x h one := by
  ipra_rw [hj] using [subst_matEq,subst_colOfMat]
  exact subMat_full x h one

theorem tensor_action (E F x y : PTm n) (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] matEq (regRep (tensorBasis E F h k) (h*k) (simpleTensor x y h k))
      (matKron (regRep E h x) (regRep F k y) h h k k) (h*k) (h*k) := by
  refine matEq_trans (tensor_regular E F x y (i := zero) pos) ?_
  exact matKron_congr_matEq (regRep_congr_matEq (first_column x h (quo_zero k)))
    (regRep_congr_matEq (first_column y k (rem_zero k)))

theorem simple_vector (x y : PTm n) (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] matEq (simpleTensor x y h k) (matKron x y h one k one) (h*k) one :=
  matEq_trans (tensor_column x y h k (i := zero) pos)
    (tensor_vectors (first_column x h (quo_zero k)) (first_column y k (rem_zero k)))

#print axioms tensor_column
#print axioms tensor_action
#print axioms simple_vector

end LeanProofs.IPRA.Analysis.RationalMetricGraph
