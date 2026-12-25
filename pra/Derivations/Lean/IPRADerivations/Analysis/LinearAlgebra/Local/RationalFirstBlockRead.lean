import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFirstBlockInclusion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowObservation

/-! # Reading a row on the first summand of a block decomposition -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalFirstBlock

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalKroneckerProduct (kron_quo_lt matKron_id)
open RationalLocalDefect (matMul_subMat_cols)
open RationalMatrixAlgebra
open RationalMetricGraph (tensor_column tensor_vectors)
open RationalOrthogonalBasis (subMat_full)
open RationalStarAlgebraTraceForm (colOfMat colOfMat_at colOfMat_congr_matEq subst_colOfMat
  stdCol subst_stdCol matMul_stdCol)

variable {m : ℕ} {Γ : List (Fm PTm m)}

/-- The columns of the inclusion are the initial standard columns. -/
theorem inclusion_column {n h d k : PTm m} (hn : Γ ⊢[PRAAx] le one n)
    (dim : Γ ⊢[PRAAx] d ≐ n*h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] matEq (colOfMat (inclusion n h) k d) (stdCol d k) d one := by
  have hk₁ := lt_congr (.eqRefl k) (one_mul h).eqSymm hk
  have hkd := lt_of_lt_of_le hk₁ (mul_le_mul_right h hn)
  have first : Γ ⊢[PRAAx] matEq (colOfMat (stdCol n zero) (quo k h) n)
      (colOfMat (identityMat n) (quo k h) n) n one := by
    ipra_rw [Order.eq_zero_of_lt_one (kron_quo_lt hk₁)] using [subst_matEq,subst_colOfMat]
    exact subMat_full (stdCol n zero) n one
  ipra_rw [dim] using [subst_matEq,subst_colOfMat,subst_stdCol]
  exact ipra_chain matEq_trans [
    tensor_column (stdCol n zero) (identityMat h) n h hk₁,
    tensor_vectors first (matEq_refl (stdCol h (rem k h)) h one),
    matEq_symm (tensor_column (identityMat n) (identityMat h) n h hkd),
    colOfMat_congr_matEq (matKron_id n h) hkd]

theorem read_inclusion (R : PTm m) {n h d k : PTm m} (hn : Γ ⊢[PRAAx] le one n)
    (dim : Γ ⊢[PRAAx] d ≐ n*h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] rationalEq (RationalRowObservation.read R (inclusion n h) d h k)
      (cell R zero k) := by
  have hkd := lt_of_lt_of_le hk (le_congr (one_mul h) dim.eqSymm (mul_le_mul_right h hn))
  have slice := matMul_subMat_cols R (inclusion n h) one d k one h
    (le_congr (succ_eq_add_one k) (.eqRefl h) hk)
  have cols := matEq_trans (matEq_symm slice) (matEq_trans
    (matMul_congr_right R one d one (inclusion_column hn dim hk)) (matMul_stdCol R one d k hkd))
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  exact rationalEq_congr (colOfMat_at (matMul R (inclusion n h) one d h) k one zero hz)
    (colOfMat_at R k one zero hz) (matEq_at cols hz hz)

#print axioms inclusion_column
#print axioms read_inclusion

end LeanProofs.IPRA.Analysis.RationalFirstBlock
