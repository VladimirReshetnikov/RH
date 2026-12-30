import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeriodKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFractionalProduct
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianCoordinateSumBound

/-! # Approximating the period rows before taking the kernel

The same error estimate works for every column. A residual of
size E/T in each real entry costs k E H/T per coordinate when
the kernel has entries bounded by H. The sample error is added
after this multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianReconstructionRoots (distance_zero_iff)
open RationalGaussianEmbedding (bounded_pair)
open RationalInnerInverse (kernel)
open RationalKroneckerProduct (kron_lt_mul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Z R J m b k i j w A E H T : PTm n}

theorem paired_of_small (ht : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] smallEntries Z (m*two) k A T)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (pairedValue Z i j) (A+A) T :=
  bounded_pair ht (smallEntries_at h (kron_lt_mul (i₂ := zero) hi Common.one_le_two) hj)
    (smallEntries_at h (kron_lt_mul (i₂ := one) hi (le_refl two)) hj)

theorem period_fit (ht : Γ ⊢[PRAAx] le one T)
    (hk : Γ ⊢[PRAAx] smallEntries (kernel J b k) k k H one)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (he : Γ ⊢[PRAAx] smallEntries (matSub Z (matMul R J (m*two) b k) (m*two) k) (m*two) k E T)
    (near : Γ ⊢[PRAAx] distanceBounded w (pairedValue (samples Z J (m*two) b k) i j) A T) :
    Γ ⊢[PRAAx] distanceBounded w
      (pairedValue (matMul R (matMul J (kernel J b k) b k k) (m*two) b k) i j)
      (A+two*(k*(E*H))) T := by
  have small := smallEntries_congr (matEq_symm (agree Z J R (m*two) b k))
    (smallEntries_mul ht he hk)
  have close := (distance_zero_iff _ _ _ ht).iffMpr (paired_of_small ht small hi hj)
  exact distance_congr (.eqRefl _) (paired_zero_of_product (period_zero R J (m*two) b k) hi hj).eqSymm
    (by ipra_ring) (.eqRefl _) (distance_triangle_same _ _ _ _ _ _ ht near close)

#print axioms paired_of_small
#print axioms period_fit

end LeanProofs.IPRA.Analysis.RationalColumnPeak
