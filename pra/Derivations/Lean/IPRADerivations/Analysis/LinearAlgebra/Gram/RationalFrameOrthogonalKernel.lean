import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartKernelSpan
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartPairRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFramePull
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBlockPositive

/-! # An orthogonal family in a second frame belongs to the first

Orthogonality to the first frame kills its constraint and negative
coordinates. On the common constraint kernel, exchanging coordinates
preserves the positive metric. The first positive coordinates must
therefore vanish as well. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (blockDiagMat)
open RationalBlockPartitions (upper)
open RationalBlockRank (unstack_zero)
open RationalBlockTriangular (zeroMat matNeg matAdd_zero_left matMul_zero_left matMul_zero_right)
open RationalBorderMetric (pairRows symmetric_block positive_block)
open RationalKernelProduct (cancel_left)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (matEq_of_matSub_zero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C G F B Y V U p h r d m : PTm n}

theorem orthogonal_rows (x : Coordinates n)
    (rows : Γ ⊢[PRAAx] matEq (pairRows G F d (r+h)) (matNeg (x.negativeRows C h d r) (r+h) d)
      (r+h) d)
    (nc : Γ ⊢[PRAAx] nonzero (determinant C h))
    (ker : Γ ⊢[PRAAx] matEq (matMul (pairRows G F d (r+h)) V (r+h) d m)
      (zeroMat (r+h) m) (r+h) m) :
    Γ ⊢[PRAAx] matEq (matMul x.constraint V r d m) (zeroMat r m) r m ⋏
      matEq (matMul x.negPart V h d m) (zeroMat h m) h m := by
  let D := x.negativeRows C h d r
  have eq := matEq_trans (matEq_symm (matMul_neg_left D V (r+h) d m))
    (matEq_trans (matMul_congr_left V _ _ _ (matEq_symm rows)) ker)
  have nil := matEq_symm (matEq_of_matSub_zero (matEq_trans (matAdd_zero_left _ _ _) eq))
  have ps := unstack_zero nil
  exact .andI ps.andE₁ (cancel_left nc (matEq_trans (matEq_symm (matMul_assoc C x.negPart V h h d m))
    (matEq_trans ps.andE₂ (matEq_symm (matMul_zero_right _ _ _ _)))))

theorem orthogonal_expansion (x : Coordinates n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (sj : Γ ⊢[PRAAx] symmetric J p) (pj : Γ ⊢[PRAAx] positivePivots J p)
    (sc : Γ ⊢[PRAAx] symmetric C h) (pc : Γ ⊢[PRAAx] positivePivots C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d))
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G Y d d) G d d)
    (fr : Γ ⊢[PRAAx] x.frame F p h r d)
    (dual : Γ ⊢[PRAAx] matEq (matMul x.dual F r d (r+h)) (upper r h) r (r+h))
    (map : Γ ⊢[PRAAx] matEq (matMul Y B d d (r+h)) F d (r+h)) :
    let W := matMul B U d (r+h) m
    (Γ ⊢[PRAAx] matEq (matMul (pairRows G F d (r+h)) W (r+h) d m) (zeroMat (r+h) m) (r+h) m) →
    (Γ ⊢[PRAAx] matEq (matMul F (matMul (x.tailRows h d r) W (r+h) d m) d (r+h) m) W d m) := by
  intro W ker
  have read := (x.chart_tail fr dual).andE₂
  have rows := x.chart_pair_rows (x.of_model gram) fr read
  have gone := x.orthogonal_rows rows (symmetric_positive_nonzero _ _ sc pc) ker
  have other := x.frame_compose fr map
  have kill {L b : PTm n} (nil : Γ ⊢[PRAAx] matEq (matMul L B b d (r+h)) (zeroMat b (r+h)) b (r+h)) :
      Γ ⊢[PRAAx] matEq (matMul L W b d m) (zeroMat b m) b m :=
    matEq_trans (matEq_symm (matMul_assoc L B U b d (r+h) m))
      (matEq_trans (matMul_congr_left U b (r+h) m nil) (matMul_zero_left _ _ _ _))
  have front := x.front_of_exchange (x.compose Y p h d r) (x.frame_balance gram iso)
    (symmetric_block _ _ _ _ sj sc) (positive_block sj pj sc pc)
    gone.andE₁ (kill other.andE₂.andE₁) gone.andE₂ (kill other.andE₁)
  exact x.frame_expansion dim nz fr dual front

#print axioms orthogonal_rows
#print axioms orthogonal_expansion

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
