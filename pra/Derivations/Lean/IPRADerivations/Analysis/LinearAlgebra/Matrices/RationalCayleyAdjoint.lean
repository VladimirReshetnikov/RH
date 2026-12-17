import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleySquareZero

/-! # Isometries from a single square-zero map with isotropic image

Use the metric adjoint for the opposite factor in the Cayley transform.
Only symmetry and nonsingularity of the ambient form are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCayley

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right transpose_zeroMat)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricAdjoint metricAdjoint_invol metricAdjoint_mul)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G M X m k : PTm n}

theorem adjoints_of_metricAdjoint (M : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    Γ ⊢[PRAAx] adjoints G M (metricAdjoint G M m) m := by
  let T := transpose M m m
  have step := matEq_trans (matEq_symm (matMul_assoc G (ratInv G m) T m m m m))
    (matEq_trans (matMul_congr_left T m m m (ratInv_mul_right G m nz)) (matMul_id_left T m m))
  exact matEq_symm (matEq_trans (matEq_symm (matMul_assoc G _ G m m m m))
    (matMul_congr_left G m m m step))

theorem adjoint_zero_of_perp
    (perp : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose M m m) G m m m) X m m k)
      (zeroMat m k) m k) :
    Γ ⊢[PRAAx] matEq (matMul (metricAdjoint G M m) X m m k) (zeroMat m k) m k := by
  let R := ratInv G m
  let T := transpose M m m
  have step := matEq_trans (matMul_congr_left X m m k (matMul_assoc (Γ := Γ) R T G m m m m))
    (matMul_assoc R (matMul T G m m m) X m m m k)
  exact matEq_trans step (matEq_trans (matMul_congr_right R m m k perp) (matMul_zero_right _ _ _ _))

theorem adjoint_square_zero (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (mm : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m) :
    let N := metricAdjoint G M m
    Γ ⊢[PRAAx] matEq (matMul N N m m m) (zeroMat m m) m m := by
  intro N
  refine matEq_trans (matEq_symm (metricAdjoint_mul G M M m nz)) ?_
  refine matEq_trans (matMul_congr_left G m m m ?_) (matMul_zero_left m m m G)
  exact matEq_trans (matMul_congr_right (ratInv G m) m m m
    (matEq_trans (transpose_congr_matEq mm) (transpose_zeroMat m m))) (matMul_zero_right _ _ _ _)

theorem adjoint_isometry (sym : Γ ⊢[PRAAx] symmetric G m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (mm : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G M m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (metricGram G (transform M (metricAdjoint G M m) m) m m) G m m := by
  have back := matEq_trans (adjoints_of_metricAdjoint (metricAdjoint G M m) nz)
    (matMul_congr_right G m m m (metricAdjoint_invol G M m sym nz))
  exact transform_isometry (adjoints_of_metricAdjoint M nz) back mm
    (adjoint_square_zero nz mm) (adjoint_zero_of_perp iso)

#print axioms adjoints_of_metricAdjoint
#print axioms adjoint_zero_of_perp
#print axioms adjoint_square_zero
#print axioms adjoint_isometry

end LeanProofs.IPRA.Analysis.RationalCayley
