import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalApplication
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelCancel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProductKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEigenColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRepresentationTransfer

/-! # A nonzero functional gives a nonsingular pairing on a field

A nonzero column in the kernel would make the functional vanish
after multiplication by an invertible element of the field. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_pair_left transpose_zeroMat)
open RationalEigenColumn (eigenColumn liveIndex liveIndex_spec)
open RationalInnerInverse (kernel kernel_zero nonzero_of_kernel_zero)
open RationalIntegralRepresentation (norm_nonzero)
open RationalKernelProduct (cancel_right)
open RationalMatrixAlgebra
open RationalMatrixTranspose (matEq_of_transpose)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (regRep matMul_stdCol stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d τ : PTm n}

theorem nonsingular (field : Γ ⊢[PRAAx] isRatField E e d)
    (live : Γ ⊢[PRAAx] neg (matEq τ (zeroMat one d) one d)) :
    Γ ⊢[PRAAx] nonzero (determinant (form E d τ) d) := by
  let H := form E d τ
  let K := kernel H d d
  have ker := kernel_zero (Γ := Γ) H d d
  apply nonzero_of_kernel_zero (A := H) (w := d)
  ipra_cases matEq_decidable K (zeroMat d d) d d as [off,on] with [field,live,ker]
  · exact off
  let j := liveIndex K d d
  let X := eigenColumn K d d
  have hit := liveIndex_spec on
  have read := matMul_stdCol K d d j hit.andE₁
  have vanish := matEq_trans (matMul_congr_right H d d one (matEq_symm read))
    (matMul_zero_pair_left (stdCol d j) one ker)
  have row := matEq_of_transpose (matEq_trans (matEq_symm (apply_form τ X field.andE₁))
    (matEq_trans vanish (matEq_symm (transpose_zeroMat one d))))
  have zero := cancel_right (W := regRep E d X) (norm_nonzero field hit.andE₂)
    (matEq_trans row (matEq_symm (matMul_zero_left one d d (regRep E d X))))
  exact .botE _ (live.impE zero)

#print axioms nonsingular

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
