import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailFlag
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSharedTails
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceColumns

/-! # Shared column tests from flags on the original action

Use an upper unitriangular block of coefficients on the standard
isotropic tail. On the last summand the opposite coefficients need
only form an invertible matrix. Both equalities use the action on
the standard columns. No inverse occurs in the flag hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMetricPairing (inverse_image)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTailSystem (of_flag of_basis)
open RationalTriangularDeterminant (upperTriangular unitDiagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X d p j k h U V C Y Z D : PTm n}

theorem shared_of_flags (p : PTm n)
    (nx : Γ ⊢[PRAAx] nonzero (determinant X d))
    (tri : Γ ⊢[PRAAx] upperTriangular V k) (unit : Γ ⊢[PRAAx] unitDiagonal V k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant Z h)) :
    let w := j+k
    let F := inclusions p h w
    let G := matMul X F d d (w+h)
    let pad := fun A => vcatMat A (zeroMat h k) w h k
    (Γ ⊢[PRAAx] matEq (matMul G (pad (vcatMat U V j k k)) d (w+h) k)
      (matMul F (pad C) d (w+h) k) d k) →
    (Γ ⊢[PRAAx] matEq (matMul G D d (w+h) h)
      (matMul F (vcatMat Y Z w h h) d (w+h) h) d h) →
    (Γ ⊢[PRAAx] sharedTests (sourceColumns X p h w d) F d j k h) := by
  intro w F G pad tail last
  let B := sourceColumns X p h w d
  have map := inverse_image F (w+h) nx
  have transfer {A R m : PTm n}
      (eq : Γ ⊢[PRAAx] matEq (matMul G A d (w+h) m) (matMul F R d (w+h) m) d m) :
      Γ ⊢[PRAAx] matEq (matMul F A d (w+h) m) (matMul B R d (w+h) m) d m :=
    cancel_left nx (matEq_trans (matEq_symm (matMul_assoc X F A d d (w+h) m))
      (matEq_trans eq (matEq_trans (matMul_congr_left R _ _ _ (matEq_symm map))
        (matMul_assoc X B R d d (w+h) m))))
  exact .andI (of_flag (transfer tail) tri unit) (of_basis (matEq_symm (transfer last)) nz)

#print axioms shared_of_flags

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
