import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneTransport

/-! # Extend a change of positive coordinates to the plane lattice

Allow a correction in the negative coordinate. The extended matrix
fixes the negative summand and both hyperbolic summands pointwise.
In particular its inverse on the selected columns is integral.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat)
open RationalBlockTriangular (blockLowerTri subst_blockLowerTri matMul_blockDiag_vcat matEq_vcatMat)
open RationalIntegralBlocks (integerRect subst_integerRect integer_rect_of_matEq)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMetricPairing (inverse_image)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B d p h r g t u : PTm n}

def extendPositive (A B p h r : PTm n) :=
  blockDiagMat (blockLowerTri A B (identityMat h) p h) (identityMat (r+r)) (p+h) (r+r)

ipra_subst extendPositive [subst_blockDiagMat,subst_blockLowerTri,subst_identityMat]

theorem extension_fixes (A B : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    let U := extendPositive A B p h r
    let S := inclusions p h r
    Γ ⊢[PRAAx] matEq (matMul U S d d (r+h)) S d (r+h) := by
  intro U S
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_blockDiag_vcat _ _ _ _ (p+h) (r+r) (r+h))
    (matEq_vcatMat (lower_fixes A B _ p h (r+h)) (matMul_id_left _ _ _))

theorem extension_inverse (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    let U := extendPositive A B p h r
    let S := inclusions p h r
    (Γ ⊢[PRAAx] nonzero (determinant U d)) →
    (Γ ⊢[PRAAx] matEq (matMul (ratInv U d) S d d (r+h)) S d (r+h)) := by
  intro U S nz
  exact cancel_left nz (matEq_trans (inverse_image S (r+h) nz) (matEq_symm (extension_fixes A B dim)))

theorem extension_preimage (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (extendPositive A B (g*h) h (t*h)) (u*h))) :
    Γ ⊢[PRAAx] integralPreimage (extendPositive A B (g*h) h (t*h)) g t u h := by
  have dim : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [size]; ipra_ring
  have cols := inclusions_integral (Γ := Γ) (g*h) h (t*h)
  ipra_rw [← dim] at cols using [subst_integerRect]
  exact integer_rect_of_matEq (wellFormedRect_matMul _ _ _ _ _) (extension_inverse dim nz) cols

#print axioms extension_inverse
#print axioms extension_preimage

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
