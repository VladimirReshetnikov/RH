import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphFrames
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEqualGramKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelGram

/-! # Recover a frame expansion from vanishing coordinates

The last rows of an invertible chart compute coefficients on the
kernel of its front rows. For two compatible charts the equality
of the exchanged Gram matrices supplies the missing positive rows. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockMatrices (vcatMat blockDiagMat)
open RationalBlockRank (stack_zero unstack_zero)
open RationalBlockTriangular (zeroMat matMul_vcat_left matEq_vcatMat matMul_zero_left)
open RationalKernelGram (kernel_gram)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMetricPairing (zero_of_equal_gram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B F V u v d m p h r J C L : PTm n}

theorem recover_on_kernel (dim : Γ ⊢[PRAAx] d ≐ u+v)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (vcatMat A B u v d) d))
    (top : Γ ⊢[PRAAx] matEq (matMul A F u d v) (zeroMat u v) u v)
    (bot : Γ ⊢[PRAAx] matEq (matMul B F v d v) (identityMat v) v v)
    (ker : Γ ⊢[PRAAx] matEq (matMul A V u d m) (zeroMat u m) u m) :
    Γ ⊢[PRAAx] matEq (matMul F (matMul B V v d m) d v m) V d m := by
  let U := matMul B V v d m
  let W := matMul F U d v m
  have first := matEq_trans (matEq_symm (matMul_assoc A F U u d v m))
    (matEq_trans (matMul_congr_left U u v m top)
      (matEq_trans (matMul_zero_left u v m U) (matEq_symm ker)))
  have last := matEq_trans (matEq_symm (matMul_assoc B F U v d v m))
    (matEq_trans (matMul_congr_left U v v m bot) (matMul_id_left U v m))
  have all := matEq_trans (matMul_vcat_left A B W u v d m)
    (matEq_trans (matEq_vcatMat first last) (matEq_symm (matMul_vcat_left A B V u v d m)))
  ipra_rw [← dim] at all using [subst_matEq,subst_matMul]
  exact cancel_left nz all

namespace Coordinates

theorem front_of_exchange (x y : Coordinates n)
    (bal : Γ ⊢[PRAAx] balance (blockDiagMat J C p h) (blockDiagMat J C p h)
      (x.exchangeWith y p h d) (y.exchangeWith x p h d) (x.system y r r d) L (p+h) d (r+r))
    (sym : Γ ⊢[PRAAx] symmetric (blockDiagMat J C p h) (p+h))
    (pos : Γ ⊢[PRAAx] positivePivots (blockDiagMat J C p h) (p+h))
    (left : Γ ⊢[PRAAx] matEq (matMul x.constraint V r d m) (zeroMat r m) r m)
    (right : Γ ⊢[PRAAx] matEq (matMul y.constraint V r d m) (zeroMat r m) r m)
    (neg : Γ ⊢[PRAAx] matEq (matMul x.negPart V h d m) (zeroMat h m) h m)
    (gone : Γ ⊢[PRAAx] matEq (matMul y.pos V p d m) (zeroMat p m) p m) :
    Γ ⊢[PRAAx] matEq (matMul (x.front p d r) V (p+r) d m) (zeroMat (p+r) m) (p+r) m := by
  let U := matMul (x.exchangeWith y p h d) V (p+h) d m
  have gram := kernel_gram (matEq_refl U (p+h) m) (stack_zero left right) bal
  have nil := zero_of_equal_gram sym pos gram (stack_zero gone neg)
  exact stack_zero (unstack_zero nil).andE₁ left

theorem frame_expansion (x : Coordinates n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d))
    (fr : Γ ⊢[PRAAx] x.frame F p h r d)
    (dual : Γ ⊢[PRAAx] matEq (matMul x.dual F r d (r+h)) (RationalBlockPartitions.upper r h) r (r+h))
    (ker : Γ ⊢[PRAAx] matEq (matMul (x.front p d r) V (p+r) d m) (zeroMat (p+r) m) (p+r) m) :
    Γ ⊢[PRAAx] matEq (matMul F (matMul (x.tailRows h d r) V (r+h) d m) d (r+h) m) V d m := by
  have rows := x.chart_tail fr dual
  have full := nonzero_of_gram nz (reorder_gram x.pos x.negPart x.constraint x.dual p h r d dim)
  exact recover_on_kernel (dim.eqTrans (by ipra_ring)) full rows.andE₁ rows.andE₂ ker

#print axioms recover_on_kernel
#print axioms front_of_exchange
#print axioms frame_expansion

end Coordinates
end LeanProofs.IPRA.Analysis.RationalMetricGraph
