import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubfieldCriterion

/-! # Field dichotomy through a scaled change of coordinates

Use the inverse of the square comparison matrix as the retraction
in the rectangular field test. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra (matEq matMul)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalRegularTransport (rectangular_field_test)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (algNorm regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_field_test {F a E e J d x : PTm n}
    (fld : Γ ⊢[PRAAx] isRatField F a d)
    (pj : Γ ⊢[PRAAx] nonzero (determinant J d))
    (eq : Γ ⊢[PRAAx] matEq
      (matMul (matMul (regRep F d (matMul J e d d one)) J d d d) (regRep E d x) d d d)
      (matMul (regRep F d (matMul J x d d one)) J d d d) d d) :
    Γ ⊢[PRAAx] matEq (regRep E d x) (zeroMat d d) d d ⋎ nonzero (algNorm E d x) :=
  rectangular_field_test fld (ratInv_mul_left J d pj) eq

#print axioms scaled_field_test

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
