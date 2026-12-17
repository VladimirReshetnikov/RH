import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSharedTailSystems
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

/-! # Tail image tests from columns adapted to a flag

The columns may carry arbitrary earlier coordinates. A nonsingular
matrix of leading coefficients lets us prescribe the entire tail.
For the common columns of two flags, unit upper triangularity is
enough, including the empty flag. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat matEq_vcatMat matMul_vcat_left)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTriangularDeterminant (upperTriangular unitDiagonal unit_upper_triangular_nonzero)

open private pad from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSharedTailSystems

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U V X d j k r h : PTm n}

theorem of_basis
    (eq : Γ ⊢[PRAAx] matEq (matMul A (vcatMat U V j k k) d (j+k) k) (matMul B X d r k) d k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant V k)) :
    Γ ⊢[PRAAx] solvable A B d j k r := by
  let Y := ratInv V k
  have cols := matEq_trans (matMul_vcat_left (Γ := Γ) U V Y j k k k)
    (matEq_vcatMat (matEq_refl _ _ _) (ratInv_mul_right V k nz))
  refine necessary (U := matMul U Y j k k) (X := matMul X Y r k k) ?_
  exact matEq_trans (matMul_congr_right A _ _ _ (matEq_symm cols))
    (matEq_trans (matEq_symm (matMul_assoc A _ Y d (j+k) k k))
      (matEq_trans (matMul_congr_left Y _ _ _ eq) (matMul_assoc B X Y d r k k)))

theorem of_flag
    (eq : let w := j+k
          Γ ⊢[PRAAx] matEq (matMul A (vcatMat (vcatMat U V j k k) (zeroMat h k) w h k) d (w+h) k)
            (matMul B (vcatMat X (zeroMat h k) w h k) d (w+h) k) d k)
    (tri : Γ ⊢[PRAAx] upperTriangular V k)
    (unit : Γ ⊢[PRAAx] unitDiagonal V k) :
    Γ ⊢[PRAAx] tailTest A B d j k :=
  of_basis (matEq_trans (matEq_symm (pad A (vcatMat U V j k k) d (j+k) h k))
    (matEq_trans eq (pad B X d (j+k) h k))) (unit_upper_triangular_nonzero V k tri unit)

#print axioms of_basis
#print axioms of_flag

end LeanProofs.IPRA.Analysis.RationalTailSystem
