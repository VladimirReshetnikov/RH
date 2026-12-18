import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerAssociation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityTensorBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace

/-! # Reflection of rational matrix identities by a nonempty family of copies -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalKroneckerProduct

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (transpose_identityMat)
open RationalDivision (multiply_one_right rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_recode)
open RationalIndependentColumns (idempotent)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose symmetric_of_matEq_transpose)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m r d i j : PTm n}

private theorem first_copy (A : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalEq (cell (matKron A (identityMat d) m r d d) (i*d+zero) (j*d+zero)) (cell A i j) :=
  rationalEq_trans (rationalEq_of_eq ((matKron_read_pair _ _ _ _ hi hj hd hd).eqTrans
    ((multiply_congr (.eqRefl _) (identityMat_diag _ _ _ hd hd (.eqRefl _))).eqTrans
      (multiply_one_right _)))) (rationalEq_recode _)

theorem cancel_id_right (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] matEq (matKron A (identityMat d) m r d d)
      (matKron B (identityMat d) m r d d) (m*d) (r*d)) :
    Γ ⊢[PRAAx] matEq A B m r := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hd,h] using [subst_matEq,subst_matKron,subst_identityMat,subst_cell,
    subst_rationalEq]
  exact rationalEq_trans (rationalEq_symm (first_copy _ hd hi hj)) (rationalEq_trans
    (matEq_at h (Order.mul_add_lt_mul hi hd) (Order.mul_add_lt_mul hj hd)) (first_copy _ hd hi hj))

theorem projector_of_copies (hd : Γ ⊢[PRAAx] le one d)
    (hs : Γ ⊢[PRAAx] symmetric B (m*d)) (hi : Γ ⊢[PRAAx] idempotent B (m*d))
    (eq : Γ ⊢[PRAAx] matEq B (matKron A (identityMat d) m m d d) (m*d) (m*d)) :
    Γ ⊢[PRAAx] symmetric A m ⋏ idempotent A m := by
  refine .andI (symmetric_of_matEq_transpose (cancel_id_right hd ?_)) (cancel_id_right hd ?_)
  · have tr := matEq_trans (transpose_matKron (Γ := Γ) A (identityMat d) m m d d)
      (matKron_congr_matEq (matEq_refl _ _ _) (transpose_identityMat d))
    exact matEq_trans (matEq_symm tr) (matEq_trans (transpose_congr_matEq (matEq_symm eq))
      (matEq_trans (symmetric_to_matEq_transpose hs) eq))
  refine matEq_trans (matEq_symm (product_id_right _ _ _ _ _ _)) ?_
  exact matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm eq))
    (matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm eq)) (matEq_trans hi eq))

#print axioms cancel_id_right
#print axioms projector_of_copies

end LeanProofs.IPRA.Analysis.RationalKroneckerProduct
