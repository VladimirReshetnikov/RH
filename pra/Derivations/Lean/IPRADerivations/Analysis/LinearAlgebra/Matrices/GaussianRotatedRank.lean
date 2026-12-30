import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotatedColumnChecks

/-! # Full column rank from rotated determinants and a recovery matrix

The only comparison between the mass S of the changes and
the denominator L is the linear inequality 32 S ≤ L. The bound
on the fixed weights can vary independently for each column. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open GaussianMatrixRotation (Columns checks small_of_rotations)
open RationalColumnPeak (samples)
open RationalEntryHeight (height)
open RationalFullRankSolver (fullColumns)
open RationalInnerInverse (kernel full_of_reference_recovery)
open RationalMatrixAlgebra (matMul rowMass smallEntries smallEntries_height)
open RationalMatrixTraceAndProjectors (matSub)
open RationalPrimeValuation (nonzero)
open RationalRealification (realify repeatRows)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {x W Z H G h k a B D T L S X Y P s r d z V p E F : PTm n} {U : PTm 2}

theorem coefficients_full_of_rotations (c : Columns)
    (metric : Γ ⊢[PRAAx] nonzero (determinant (realify X Y s s) (s*two)))
    (hl : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] fullColumns V p k)
    (mass : Γ ⊢[PRAAx] rowMass H G p (h*two) a D)
    (room : Γ ⊢[PRAAx] le (succ F) (two*(two*S)*B))
    (budget : Γ ⊢[PRAAx] le (two*(two*(two*(two*(two*S))))) L) :
    let J := matMul (actRows (repeatRows U) P (s*two) r d z) W (s*two) d k
    let K := kernel J (s*two) k
    let Q := samples Z J (h*two) (s*two) k
    (Γ ⊢[PRAAx] checks c J (s*two) k Q h x (height K k k) L T S B F) →
    (Γ ⊢[PRAAx] smallEntries (matSub (matMul V K p k k) (matMul H Q p (h*two) k) p k) p k E T) →
    (Γ ⊢[PRAAx] lt ((E+a*B)*succ (matMul V K p k k)) T) →
    (Γ ⊢[PRAAx] fullColumns (matMul (coefficients X Y P U s r d z) W (s*two) d k) (s*two) k) := by
  intro J K Q rows near gap
  have ht := le_trans (Common.one_le_succ _) gap
  have small := small_of_rotations c ht hl (smallEntries_height K k k) room budget rows
  exact full_with_inverse metric (full_of_reference_recovery hd hv mass small near gap)

#print axioms coefficients_full_of_rotations

end LeanProofs.IPRA.Analysis.RationalRowProducts
