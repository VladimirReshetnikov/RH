import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelSamples
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeakCoefficients

/-! # Column independence from approximate kernel sums

Use the same sampled kernel on both sides of the comparison.
Thus neither the normalization by the metric nor a matrix of
reconstruction coefficients is needed in either sum. The
precision test concerns the raw row action on the input columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1660000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open GaussianRationalRelativeNormAlgebra (room_of_cube positive_of_cube cube_le_power)
open RationalColumnPeak (kernelChecks samples paired_of_kernels small_of_paired)
open RationalFullRankSolver (fullColumns)
open RationalInnerInverse (readerTest precision full_of_samples)
open RationalMatrixAlgebra (matEq_refl matMul smallEntries)
open RationalPrimeValuation (nonzero)
open RationalRealification (realify repeatRows)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {N M x L W J Z H m k b a B D T R c e X Y P s r d z : PTm n}
  {F U V C g t u S : PTm 2}

theorem sample_bound_of_kernel_checks (hn : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] le one T)
    (hl : Γ ⊢[PRAAx] le one L) (room : Γ ⊢[PRAAx] le (two*(two*(two*(two*(two*W))))) L)
    (tests : Γ ⊢[PRAAx] kernelChecks F U V C g t u N M x L W Y Y m k B T) :
    Γ ⊢[PRAAx] smallEntries Y (m*two) k B T :=
  small_of_paired ht (matEq_refl _ _ _) (paired_of_kernels hn ht hl room tests)

theorem rank_of_kernel_checks (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one L)
    (room : Γ ⊢[PRAAx] le (two*(two*(two*(two*(two*W))))) L)
    (reader : Γ ⊢[PRAAx] readerTest H Z J (m*two) b k a B D T)
    (tests : Γ ⊢[PRAAx] kernelChecks F U V C g t u N M x L W
      (samples Z J (m*two) b k) (samples Z J (m*two) b k) m k B T) :
    Γ ⊢[PRAAx] fullColumns J b k :=
  full_of_samples reader (sample_bound_of_kernel_checks hn (precision reader) hl room tests)

theorem coefficients_full_of_kernels
    (metric : Γ ⊢[PRAAx] nonzero (determinant (realify X Y s s) (s*two)))
    (hn : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le one R)
    (hc : Γ ⊢[PRAAx] le (num 6) c) (he : Γ ⊢[PRAAx] le (num 3) e) :
    let A := matMul (actRows (repeatRows S) P (s*two) r d z) L (s*two) d k
    let Q := samples Z A (m*two) (s*two) k
    (Γ ⊢[PRAAx] readerTest H Z A (m*two) (s*two) k a B D T) →
    (Γ ⊢[PRAAx] kernelChecks F U V C g t u N M x (R * monus (pw c e) two)
      (R*c) Q Q m k B T) →
    (Γ ⊢[PRAAx] fullColumns (matMul (coefficients X Y P S s r d z) L (s*two) d k) (s*two) k) := by
  intro A Q reader tests
  have cube := cube_le_power (B := c) (by ipra_le sl hc + 5) he
  exact full_with_inverse metric (rank_of_kernel_checks hn (positive_of_cube hr hc cube)
    (room_of_cube R hc cube) reader tests)

#print axioms sample_bound_of_kernel_checks
#print axioms rank_of_kernel_checks
#print axioms coefficients_full_of_kernels

end LeanProofs.IPRA.Analysis.RationalRowProducts
