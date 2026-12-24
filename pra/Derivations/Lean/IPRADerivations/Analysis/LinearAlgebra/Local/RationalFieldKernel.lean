import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPrecision
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Detecting zero in a represented field at one finite precision

A nonzero element acts invertibly in the regular representation.
It cannot kill a primitive column to the precision determined by
its inverse. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isRatField isRatField_zero_or_nonzero_inRegAlg)
open RationalBlockTriangular (zeroMat)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixAlgebra
open RationalMatrixValuation (kernelPrecision singular_of_kernel)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m A U p r : PTm n}

theorem zero_of_kernel (field : Γ ⊢[PRAAx] isRatField E e m)
    (act : Γ ⊢[PRAAx] inRegAlg E e m A)
    (hp : Γ ⊢[PRAAx] prime p) (live : Γ ⊢[PRAAx] neg (peDivRect p one U m r))
    (high : Γ ⊢[PRAAx] peDivRect p (kernelPrecision p A m) (matMul A U m m r) m r) :
    Γ ⊢[PRAAx] matEq A (zeroMat m m) m m := by
  have singular := singular_of_kernel hp live high
  exact .orE (isRatField_zero_or_nonzero_inRegAlg field act) .hyp0
    (.botE _ (singular.wk.impE .hyp0))

#print axioms zero_of_kernel

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
