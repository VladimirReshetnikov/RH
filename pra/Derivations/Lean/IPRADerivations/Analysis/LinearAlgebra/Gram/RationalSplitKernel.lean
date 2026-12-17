import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConstraintPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricGramOrder

/-! # The positive Gram matrix on a constraint kernel

On the kernel the hyperbolic terms drop out. Adding back the
negative Gram matrix recovers the positive one. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq matAdd_zero_right
  matMul_zero_left matMul_zero_right)
open RationalDeterminantOrder (metricGram_add_metric)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matAdd_sub_cancel)
open private vanish from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConstraintPair

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C G p h d r V m : PTm n}

theorem defect_on_kernel (x : Coordinates n)
    (ker : Γ ⊢[PRAAx] matEq (matMul x.constraint V r d m) (zeroMat r m) r m) :
    Γ ⊢[PRAAx] matEq (metricGram (x.defect x d r) V d m) (zeroMat m m) m m := by
  let T := transpose V d m
  let D := transpose x.dual r d
  have a := matEq_trans (matMul_congr_left V _ _ _ (vanish x.dual ker)) (matMul_zero_left m d m V)
  have kill := matEq_trans (matMul_assoc D x.constraint V d r d m)
    (matEq_trans (matMul_congr_right D _ _ _ ker) (matMul_zero_right d r m D))
  have b := matEq_trans (matMul_assoc T _ V m d d m)
    (matEq_trans (matMul_congr_right T _ _ _ kill) (matMul_zero_right m d m T))
  exact matEq_trans (metricGram_add_metric _ _ V d m)
    (matEq_trans (matAdd_congr_matEq a b) (matAdd_zero_right _ m m))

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
