import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphDefect
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelGram

/-! # The positive Gram matrix on a constraint kernel

On the kernel the hyperbolic terms drop out. Adding back the
negative Gram matrix recovers the positive one. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalKernelGram (correction_zero)
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq matAdd_zero_right)
open RationalDeterminantOrder (metricGram_add_metric)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matAdd_sub_cancel)


variable {n : ℕ} {Γ : List (Fm PTm n)} {J C G p h d r V m : PTm n}

theorem defect_on_kernel (x : Coordinates n)
    (ker : Γ ⊢[PRAAx] matEq (matMul x.constraint V r d m) (zeroMat r m) r m) :
    Γ ⊢[PRAAx] matEq (metricGram (x.defect x d r) V d m) (zeroMat m m) m m :=
  correction_zero x.dual ker

theorem split_kernel (x : Coordinates n)
    (split : Γ ⊢[PRAAx] x.split x J C G p h d r)
    (ker : Γ ⊢[PRAAx] matEq (matMul x.constraint V r d m) (zeroMat r m) r m) :
    Γ ⊢[PRAAx] matEq (matAdd (metricGram G V d m) (metricGram C (matMul x.negPart V h d m) h m) m m)
      (metricGram J (matMul x.pos V p d m) p m) m m := by
  let A := metricGram J x.pos p d
  let B := metricGram C x.negPart h d
  let D := x.defect x d r
  have sum := matEq_trans (matAdd_congr_matEq (matEq_symm split) (matEq_refl B d d))
    (matAdd_sub_cancel A B d d)
  have restrict := matEq_trans (metricGram_add_metric G D V d m)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ m m) (x.defect_on_kernel ker))
      (matAdd_zero_right _ m m))
  refine matEq_trans (matAdd_congr_matEq (matEq_symm restrict)
    (metricGram_right_factor C x.negPart V h d m)) ?_
  exact matEq_trans (matEq_symm (metricGram_add_metric _ B V d m))
    (matEq_trans (metricGram_congr_matEq sum (matEq_refl V d m))
      (matEq_symm (metricGram_right_factor J x.pos V p d m)))

#print axioms defect_on_kernel
#print axioms split_kernel

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
