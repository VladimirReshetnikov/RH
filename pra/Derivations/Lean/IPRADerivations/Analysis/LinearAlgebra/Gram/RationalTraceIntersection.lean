import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTailRank
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFullColumnKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCellWidths

/-! # Distinguish original and reduced isotropic pairs

An intersection with freely prescribed trailing coordinates bounds
the rank of any projected image killing the standard space. In the
full column rank presentation used for the frame determinant, the
intersection must already have been removed. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockMatrices (vcatMat subMat)
open RationalBlockTriangular (matNeg zeroMat matMul_zero_left)
open RationalIntegralProjection (rank rank_of_kernel_tail disjoint_columns)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X S F U V p h d r j k b w : PTm n}

namespace RationalIntegralPlane

theorem rank_of_intersection
    (dim : Γ ⊢[PRAAx] r ≐ j+k)
    (kill : Γ ⊢[PRAAx] matEq (matMul F S b d r) (zeroMat b r) b r)
    (lift : Γ ⊢[PRAAx] matEq (matMul X (matMul S (vcatMat U (identityMat k) j k k) d r k) d d k)
      (matMul S V d r k) d k) :
    Γ ⊢[PRAAx] le (rank (matMul (matMul F X b d d) S b d r) b r) j := by
  let T := vcatMat U (identityMat k) j k k
  refine rank_of_kernel_tail (U := U) dim (matEq_trans (matMul_assoc _ S T b d r k) ?_)
  refine matEq_trans (matMul_assoc F X _ b d d k) (matEq_trans (matMul_congr_right F b d k lift) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc F S V b d r k))
    (matEq_trans (matMul_congr_left V b r k kill) (matMul_zero_left b r k V))

theorem source_disjoint (nx : Γ ⊢[PRAAx] nonzero (determinant X d))
    (full : Γ ⊢[PRAAx] rank (sourcePair X p h r d) d (r+r) ≐ r+r)
    (same : let S := standardColumns p h r d
            Γ ⊢[PRAAx] matEq (matMul X (matMul S U d r w) d d w) (matMul S V d r w) d w) :
    Γ ⊢[PRAAx] matEq U (zeroMat r w) r w ⋏ matEq V (zeroMat r w) r w := by
  let Y := matNeg (subMat (sourceColumns X p h r d) zero zero d r) d r
  have ret := matEq_trans (matEq_symm (matMul_assoc X Y V d d r w))
    (matMul_congr_left V d r w (restore_standard p h r nx))
  exact disjoint_columns full (cancel_left nx (matEq_trans same (matEq_symm ret)))

#print axioms rank_of_intersection
#print axioms source_disjoint

end RationalIntegralPlane

namespace PairedDiscriminants.TraceDiagram.MotionPair

open RationalIntegralPlane

theorem image_of_intersection {z : MotionPair n} {P N g : PTm n}
    (chart : z.chart = coordinates P N g z.blocks h)
    (size : Γ ⊢[PRAAx] z.u ≐ g+one+(z.blocks+z.blocks))
    (dim : Γ ⊢[PRAAx] z.blocks*h ≐ j+k)
    (lift : let d := z.u*h
            let r := z.blocks*h
            let S := standardColumns (g*h) h r d
            Γ ⊢[PRAAx] matEq (matMul X (matMul S (vcatMat U (identityMat k) j k k) d r k) d d k)
              (matMul S V d r k) d k) :
    Γ ⊢[PRAAx] le (z.imageCount g h X) j := by
  have width : Γ ⊢[PRAAx] z.u*h ≐ g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [size]; ipra_ring
  unfold imageCount
  rw [chart]
  exact rank_of_intersection dim (joint_kernel _ width) lift

#print axioms image_of_intersection

end PairedDiscriminants.TraceDiagram.MotionPair
end LeanProofs.IPRA.Analysis
