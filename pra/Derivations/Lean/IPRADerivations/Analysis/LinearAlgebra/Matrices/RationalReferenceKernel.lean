import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampleMassRecovery
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelCoefficients

/-! # A kernel rank test with a fixed comparison matrix

Recover the action of the comparison matrix on the kernel by a
weighted sum of samples. The code used in the separation test is
fixed once the comparison matrix and the raw row action are fixed.
The sampling grid can be chosen afterwards. -/

set_option autoImplicit false
set_option maxHeartbeats 1770000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open GaussianRationalRelativeNormAlgebra (room_of_cube positive_of_cube cube_le_power)
open RationalColumnPeak (kernelChecks samples)
open RationalFullRankSolver (fullColumns)
open RationalInnerInverse (kernel full_of_reference_recovery)
open RationalMatrixAlgebra (matMul rowMass smallEntries)
open RationalMatrixTraceAndProjectors (matSub)
open RationalPrimeValuation (nonzero)
open RationalRealification (realify repeatRows)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {N M x L Z H G m k a B D T R c e X Y P s r d z V p E : PTm n}
  {F U W C g t u S : PTm 2}

theorem coefficients_full_of_reference_samples
    (metric : Γ ⊢[PRAAx] nonzero (determinant (realify X Y s s) (s*two)))
    (hn : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le one R)
    (hc : Γ ⊢[PRAAx] le (num 6) c) (he : Γ ⊢[PRAAx] le (num 3) e)
    (hd : Γ ⊢[PRAAx] le one D) (hv : Γ ⊢[PRAAx] fullColumns V p k)
    (mass : Γ ⊢[PRAAx] rowMass H G p (m*two) a D) :
    let A := matMul (actRows (repeatRows S) P (s*two) r d z) L (s*two) d k
    let K := kernel A (s*two) k
    let Q := samples Z A (m*two) (s*two) k
    (Γ ⊢[PRAAx] kernelChecks F U W C g t u N M x (R * monus (pw c e) two)
      (R*c) Q Q m k B T) →
    (Γ ⊢[PRAAx] smallEntries (matSub (matMul V K p k k) (matMul H Q p (m*two) k) p k) p k E T) →
    (Γ ⊢[PRAAx] lt ((E+a*B)*succ (matMul V K p k k)) T) →
    (Γ ⊢[PRAAx] fullColumns (matMul (coefficients X Y P S s r d z) L (s*two) d k) (s*two) k) := by
  intro A K Q tests near gap
  have cube := cube_le_power (B := c) (by ipra_le sl hc + 5) he
  have ht := le_trans (Common.one_le_succ _) gap
  have small := sample_bound_of_kernel_checks hn ht (positive_of_cube hr hc cube)
    (room_of_cube R hc cube) tests
  exact full_with_inverse metric (full_of_reference_recovery hd hv mass small near gap)

#print axioms coefficients_full_of_reference_samples

end LeanProofs.IPRA.Analysis.RationalRowProducts
