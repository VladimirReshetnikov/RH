import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNoisyRecovery
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelColumn
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder

/-! # Paired values of a period matrix on its kernel

Every row combination of the periods vanishes on the kernel.
Both entries of each complex sample are computed by matrix
multiplication, so even the paired code agrees exactly with zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianReconstructionRoots (distance_zero_iff)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalGaussianEmbedding (embed_zero scalar_recode_zero)
open RationalInnerInverse (kernel kernel_zero)
open RationalKernelColumn (entry_zero)
open RationalKroneckerProduct (kron_lt_mul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A R J X m b k i j w B T : PTm n}

theorem paired_zero_of_product
    (eq : Γ ⊢[PRAAx] matEq (matMul A X (m*two) b k) (zeroMat (m*two) k) (m*two) k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] pairedValue (matMul A X (m*two) b k) i j ≐ qzero := by
  have re := entry_zero eq (kron_lt_mul (i₂ := zero) hi Common.one_le_two) hj
  have im := entry_zero eq (kron_lt_mul (i₂ := one) hi (le_refl two)) hj
  exact (congrPairT (re.eqTrans scalar_recode_zero.eqSymm) im).eqTrans embed_zero

theorem period_zero (R J m b k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul R (matMul J (kernel J b k) b k k) m b k) (zeroMat m k) m k :=
  matEq_trans (matMul_congr_right R m b k (kernel_zero J b k)) (matMul_zero_right m b k R)

theorem period_samples_zero (R J b : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] pairedValue (samples (matMul R J (m*two) b k) J (m*two) b k) i j ≐ qzero :=
  paired_zero_of_product (matEq_trans (matMul_assoc R J (kernel J b k) (m*two) b k k)
    (period_zero R J (m*two) b k)) hi hj

theorem bounded_of_period (ht : Γ ⊢[PRAAx] le one T)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (near : Γ ⊢[PRAAx] distanceBounded w
      (pairedValue (matMul R (matMul J (kernel J b k) b k k) (m*two) b k) i j) B T) :
    Γ ⊢[PRAAx] bounded w B T :=
  (distance_zero_iff w B T ht).iffMp (distance_congr (.eqRefl _)
    (paired_zero_of_product (period_zero R J (m*two) b k) hi hj) (.eqRefl _) (.eqRefl _) near)

#print axioms paired_zero_of_product
#print axioms period_zero
#print axioms period_samples_zero
#print axioms bounded_of_period

end LeanProofs.IPRA.Analysis.RationalColumnPeak
