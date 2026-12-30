import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeakCoefficients
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairedMean

/-! # A finite averaging test for normalized row coefficients

Carry out the sampling and averaging before changing the target
metric. The normalization matters only through invertibility
on the left. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open RationalColumnPeak (samples residual meanTests paired_of_means full_of_complex_samples)
open RationalFullRankSolver (fullColumns)
open RationalInnerInverse (readerTest)
open RationalMatrixAlgebra (matMul)
open RationalPrimeValuation (nonzero)
open RationalRealification (realify repeatRows)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X Y Z H J R L P m b s r d k z a B D T N x : PTm n} {S f g : PTm 2}

theorem rank_of_means (hn : Γ ⊢[PRAAx] le one N)
    (reader : Γ ⊢[PRAAx] readerTest H Z J (m*two) b k a B D T)
    (tests : Γ ⊢[PRAAx] meanTests f g N x (samples Z J (m*two) b k)
      (residual Z J R (m*two) b k) m k B T) :
    Γ ⊢[PRAAx] fullColumns J b k :=
  full_of_complex_samples (R := R) reader (paired_of_means hn tests)

theorem coefficients_full_of_means
    (metric : Γ ⊢[PRAAx] nonzero (determinant (realify X Y s s) (s*two)))
    (hn : Γ ⊢[PRAAx] le one N) :
    let A := matMul (actRows (repeatRows S) P (s*two) r d z) L (s*two) d k
    (Γ ⊢[PRAAx] readerTest H Z A (m*two) (s*two) k a B D T) →
    (Γ ⊢[PRAAx] meanTests f g N x (samples Z A (m*two) (s*two) k)
      (residual Z A R (m*two) (s*two) k) m k B T) →
    (Γ ⊢[PRAAx] fullColumns (matMul (coefficients X Y P S s r d z) L (s*two) d k) (s*two) k) := by
  intro A reader tests
  exact full_with_inverse metric (rank_of_means hn reader tests)

#print axioms rank_of_means
#print axioms coefficients_full_of_means

end LeanProofs.IPRA.Analysis.RationalRowProducts
