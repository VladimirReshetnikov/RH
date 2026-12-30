import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExponentialChecks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReferenceKernel

/-! # Column rank from finite exponential averages

The metric is removed before computing the kernel and its height.
The comparison uses one scalar pairing and a single aggregate
period per significant column. The recovery matrix may have more
rows than columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2360000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open GaussianRationalRelativeNormAlgebra (room_of_cube positive_of_cube cube_le_power)
open RationalColumnPeak (exponentialChecks small_of_exponential samples)
open RationalEntryHeight (height)
open RationalFullRankSolver (fullColumns)
open RationalInnerInverse (kernel full_of_reference_recovery)
open RationalMatrixAlgebra (matMul rowMass smallEntries smallEntries_height)
open RationalMatrixTraceAndProjectors (matSub)
open RationalPrimeValuation (nonzero)
open RationalRealification (realify repeatRows)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {x L Z H G h k a B D T R c e X Y P s r d z V p E m u N t F : PTm n}
  {α β C Δ count w W g I U v rows factors err residual S : PTm 2}

theorem coefficients_full_of_exponential_samples
    (metric : Γ ⊢[PRAAx] nonzero (determinant (realify X Y s s) (s*two)))
    (hr : Γ ⊢[PRAAx] le one R)
    (hc : Γ ⊢[PRAAx] le (num 6) c) (he : Γ ⊢[PRAAx] le (num 3) e)
    (hd : Γ ⊢[PRAAx] le one D) (hv : Γ ⊢[PRAAx] fullColumns V p k)
    (mass : Γ ⊢[PRAAx] rowMass H G p (h*two) a D)
    (room : Γ ⊢[PRAAx] le (succ F) (two*(two*(R*c))*B)) :
    let J := matMul (actRows (repeatRows S) P (s*two) r d z) L (s*two) d k
    let K := kernel J (s*two) k
    let Q := samples Z J (h*two) (s*two) k
    (Γ ⊢[PRAAx] exponentialChecks α β C Δ count w W g I U v rows factors err residual
      J (s*two) k Q h x (height K k k) (R * monus (pw c e) two) T (R*c) B m u N t F) →
    (Γ ⊢[PRAAx] smallEntries (matSub (matMul V K p k k) (matMul H Q p (h*two) k) p k) p k E T) →
    (Γ ⊢[PRAAx] lt ((E+a*B)*succ (matMul V K p k k)) T) →
    (Γ ⊢[PRAAx] fullColumns (matMul (coefficients X Y P S s r d z) L (s*two) d k) (s*two) k) := by
  intro J K Q checks near gap
  have cube := cube_le_power (B := c) (by ipra_le sl hc + 5) he
  have ht := le_trans (Common.one_le_succ _) gap
  have small := small_of_exponential ht (positive_of_cube hr hc cube)
    (smallEntries_height K k k) room (room_of_cube R hc cube) checks
  exact full_with_inverse metric (full_of_reference_recovery hd hv mass small near gap)

#print axioms coefficients_full_of_exponential_samples

end LeanProofs.IPRA.Analysis.RationalRowProducts
