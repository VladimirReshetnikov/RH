import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Inversion and adjoints for a repeated block metric

Taking adjoints reverses a one-sided inverse, including for rectangular
matrices. Uniqueness then identifies the inverse of a square adjoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockAlgebraDeterminant (determinant_starAdjoint)
open RationalBlockTriangular (transpose_identityMat)
open RationalKroneckerProduct (matMul_matKron matKron_congr_matEq matKron_id)
open RationalLocalExceptional (matInv_unique)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric starAdjoint blockMetric_mul_starAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T h M N u v : PTm n}

theorem adjoint_right_inverse (ht : Γ ⊢[PRAAx] nonzero (determinant T h))
    (inv : Γ ⊢[PRAAx] matEq (matMul N M (v*h) (u*h) (v*h)) (identityMat (v*h)) (v*h) (v*h)) :
    Γ ⊢[PRAAx] matEq (matMul (starAdjoint T M u v h) (starAdjoint T N v u h) (v*h) (u*h) (v*h))
      (identityMat (v*h)) (v*h) (v*h) := by
  let m := u*h
  let k := v*h
  let D := blockMetric T u h
  let G := blockMetric T v h
  let R := blockMetric (ratInv T h) v h
  let A := transpose M m k
  let B := transpose N k m
  let Q := starAdjoint T N v u h
  have unit := matEq_trans (matEq_symm (transpose_matMul N M k m k))
    (matEq_trans (transpose_congr_matEq inv) (transpose_identityMat k))
  have inner := matEq_trans (matMul_assoc A D Q k m m k)
    (matEq_trans (matMul_congr_right A k m k (blockMetric_mul_starAdjoint T N v u h ht))
      (matEq_trans (matEq_symm (matMul_assoc A B G k m k k))
        (matEq_trans (matMul_congr_left G k k k unit) (matMul_id_left G k k))))
  refine matEq_trans (matMul_assoc R _ Q k k m k) (matEq_trans (matMul_congr_right R k k k inner) ?_)
  exact matEq_trans (matMul_matKron (identityMat v) (ratInv T h) (identityMat v) T v v v h h h)
    (matEq_trans (matKron_congr_matEq (matMul_id_left _ v v) (ratInv_mul_left T h ht)) (matKron_id v h))

theorem adjoint_inverse (ht : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hm : Γ ⊢[PRAAx] nonzero (determinant M (v*h))) :
    let P := starAdjoint T M v v h
    Γ ⊢[PRAAx] nonzero (determinant P (v*h)) ⋏
      matEq (ratInv P (v*h)) (starAdjoint T (ratInv M (v*h)) v v h) (v*h) (v*h) := by
  intro P
  have nz := nonzero_of_rationalEq hm (determinant_starAdjoint T M v h ht)
  exact .andI nz (matInv_unique P _ _ (v*h) (ratInv_mul_left P (v*h) nz)
    (adjoint_right_inverse ht (ratInv_mul_left M (v*h) hm)))

#print axioms adjoint_right_inverse
#print axioms adjoint_inverse

end LeanProofs.IPRA.Analysis.RationalCoupled
