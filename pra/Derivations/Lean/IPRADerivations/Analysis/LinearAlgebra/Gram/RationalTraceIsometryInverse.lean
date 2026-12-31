import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalBlockGram

/-! # Integral inverses of regular trace isometries

The inverse equals the adjoint. On each regular block the latter acts
by the integral involution, so the argument also covers primes dividing
the determinant of the trace form. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIndependentColumns (induced_left_inverse)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matInv_unique)
open RationalMatrixValuation (integral_rect_adjoint)
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram blockMetric determinant_blockMetric_nonzero)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a C H U h A : PTm n}

theorem isometry_inverse_eq_adjoint (nz : Γ ⊢[PRAAx] nonzero (determinant H h))
    (f : Γ ⊢[PRAAx] isometry E a H U h A) :
    let W := blockMetric H U h
    let m := U*h
    Γ ⊢[PRAAx] matEq (ratInv A m) (rectMetricAdjoint W W A m m) m m :=
  matEq_symm (matInv_unique A _ _ (U*h)
    (induced_left_inverse _ _ _ _ _ (determinant_blockMetric_nonzero U nz) f.andE₂)
    (ratInv_mul_right A (U*h) f.andE₁.andE₂))

theorem integral_isometry_inverse (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] isometry E a (basisTraceGram E C h) U h A)
    (ia : Γ ⊢[PRAAx] integralRect p A (U*h) (U*h)) :
    Γ ⊢[PRAAx] integralRect p (ratInv A (U*h)) (U*h) (U*h) := by
  unfold traceBasis at b
  ipra_rcases b as ⟨hh,star,basis,ic,unit,d⟩
  have nz := symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (isometry_inverse_eq_adjoint nz f)
    (integral_rect_adjoint hp basis hh unit ic star nz f.andE₁.andE₁ ia)

#print axioms isometry_inverse_eq_adjoint
#print axioms integral_isometry_inverse

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
