import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCayleyTraceAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCayleyAdjoint

/-! # Both Cayley inverses for the regular trace adjoint

The inverses of I±M are themselves regular block maps. Their adjoints
are therefore integral at the same prime and invert I±M†. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_id isBlockAlgMat_add
  isBlockAlgMat_sub)
open RationalLocalCayley (regular adjoint_regular)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (basisTraceGram starAdjoint blockMetric_mul_starAdjoint
  determinant_blockMetric_nonzero)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a C U h M P Q : PTm n}

theorem trace_adjoint_regular (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a U U h M)
    (ok : Γ ⊢[PRAAx] regular p M P Q (U*h)) :
    let H := basisTraceGram E C h
    Γ ⊢[PRAAx] regular p (starAdjoint H M U U h) (starAdjoint H P U U h)
      (starAdjoint H Q U U h) (U*h) := by
  have alg := b.andE₂.andE₁.andE₁
  have d := b.andE₂.andE₂.andE₂.andE₂.andE₂
  have nz := symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  have i := isBlockAlgMat_id E a U h alg.andE₁
  have l := regular_unit_inverse hp alg (isBlockAlgMat_add i lin) ok.andE₂.andE₁
  have r := regular_unit_inverse hp alg (isBlockAlgMat_sub i lin) ok.andE₂.andE₂
  exact adjoint_regular hp (determinant_blockMetric_nonzero U nz)
    (matEq_symm (blockMetric_mul_starAdjoint _ M U U h nz))
    (matEq_symm (blockMetric_mul_starAdjoint _ P U U h nz))
    (matEq_symm (blockMetric_mul_starAdjoint _ Q U U h nz))
    (integral_trace_adjoint hp b lin ok.andE₁)
    (integral_trace_adjoint hp b l.andE₁ ok.andE₂.andE₁.andE₂.andE₁)
    (integral_trace_adjoint hp b r.andE₁ ok.andE₂.andE₂.andE₂.andE₁) ok

#print axioms trace_adjoint_regular

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
