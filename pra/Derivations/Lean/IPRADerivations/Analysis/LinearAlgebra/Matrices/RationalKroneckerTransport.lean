import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Changing the first factor of a tensor product

A rectangular intertwining matrix remains an intertwiner on adjoining
an arbitrary second factor. A left inverse suffices to recover the
transported matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalKroneckerProduct

open_ipra
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero nonzero_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m r h J L S U C Q : PTm n}

theorem outer_intertwine (Q h : PTm n)
    (tr : Γ ⊢[PRAAx] matEq (matMul J S m r r) (matMul U J m m r) m r) :
    let B := matKron J (identityMat h) m r h h
    Γ ⊢[PRAAx] matEq (matMul (matKron U Q m m h h) B (m*h) (m*h) (r*h))
      (matMul B (matKron S Q r r h h) (m*h) (r*h) (r*h)) (m*h) (r*h) := by
  intro B
  exact ipra_chain matEq_trans [
    matMul_matKron U Q J (identityMat h) m m r h h h,
    matKron_congr_matEq (matEq_symm tr)
      (matEq_trans (matMul_id_right Q h h) (matEq_symm (matMul_id_left Q h h))),
    matEq_symm (matMul_matKron J (identityMat h) S Q m r r h h h)]

theorem outer_nonsingular (h : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant J m)) :
    Γ ⊢[PRAAx] nonzero (determinant (matKron J (identityMat h) m m h h) (m*h)) :=
  nonzero_of_rationalEq (nonzero_power h nz) (determinant_matKron_id_right J m h)

/-- The matrix L can be any retraction of the extended change of coordinates. -/
theorem outer_transfer
    (tr : Γ ⊢[PRAAx] matEq (matMul J S m r r) (matMul U J m m r) m r)
    (shape : Γ ⊢[PRAAx] matEq C (matKron U Q m m h h) (m*h) (m*h))
    (left : Γ ⊢[PRAAx] matEq (matMul L (matKron J (identityMat h) m r h h) (r*h) (m*h) (r*h))
      (identityMat (r*h)) (r*h) (r*h)) :
    let B := matKron J (identityMat h) m r h h
    Γ ⊢[PRAAx] matEq (matMul L (matMul C B (m*h) (m*h) (r*h)) (r*h) (m*h) (r*h))
      (matKron S Q r r h h) (r*h) (r*h) := by
  intro B
  have step := matEq_trans (matMul_congr_left B (m*h) (m*h) (r*h) shape)
    (outer_intertwine Q h tr)
  exact matEq_trans (matMul_congr_right L (r*h) (m*h) (r*h) step)
    (matMul_inverse_pair_left _ _ left)

theorem ratInv_outer_transfer (nz : Γ ⊢[PRAAx] nonzero (determinant J m))
    (tr : Γ ⊢[PRAAx] matEq (matMul J S m m m) (matMul U J m m m) m m)
    (shape : Γ ⊢[PRAAx] matEq C (matKron U Q m m h h) (m*h) (m*h)) :
    let B := matKron J (identityMat h) m m h h
    Γ ⊢[PRAAx] matEq (matMul (ratInv B (m*h)) (matMul C B (m*h) (m*h) (m*h)) (m*h) (m*h) (m*h))
      (matKron S Q m m h h) (m*h) (m*h) :=
  outer_transfer tr shape (ratInv_mul_left _ _ (outer_nonsingular h nz))

/-- Acting separately on the two tensor factors computes the simultaneous action. -/
theorem separate_factors (S Q m r h : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matKron S (identityMat h) m r h h)
      (matKron (identityMat r) Q r r h h) (m*h) (r*h) (r*h))
      (matKron S Q m r h h) (m*h) (r*h) :=
  matEq_trans (matMul_matKron S (identityMat h) (identityMat r) Q m r r h h h)
    (matKron_congr_matEq (matMul_id_right S m r) (matMul_id_left Q h h))

#print axioms outer_intertwine
#print axioms outer_nonsingular
#print axioms outer_transfer
#print axioms ratInv_outer_transfer
#print axioms separate_factors

end LeanProofs.IPRA.Analysis.RationalKroneckerProduct
