import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCorrection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement

/-! # The reduced form as the Gram matrix of exchanged coordinates

The first negative term restores the positive Gram matrix on
the first constraint kernel. The second supplies the negative
coordinates of the other frame with a positive sign. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (vcatMat blockDiagMat)
open RationalBlockRank (unstack_zero)
open RationalBlockTriangular (zeroMat matNeg matAdd_assoc matAdd_congr_matEq matMul_vcat_left)
open RationalBorderMetric (cross pairRows correction_term cross_vcat reduced)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G J F B C p r h d V m P : PTm n}

theorem reduced_exchange (x y : Coordinates n)
    (split : Γ ⊢[PRAAx] x.split x J C G p h d r)
    (ker : Γ ⊢[PRAAx] matEq (matMul x.constraint V r d m) (zeroMat r m) r m)
    (sym : Γ ⊢[PRAAx] symmetric (blockDiagMat C C h h) (h+h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat C C h h) (h+h))) :
    let K := blockDiagMat C C h h
    let H := blockDiagMat J C p h
    let L := matMul (x.exchangeWith y p h d) V (p+h) d m
    (Γ ⊢[PRAAx] matEq (RationalBorderMetric.correction G K P V d (h+h) m)
      (vcatMat (matMul x.negPart V h d m) (matMul y.negPart V h d m) h h m) (h+h) m) →
    (Γ ⊢[PRAAx] matEq (reduced G K P V d (h+h) m) (metricGram H L (p+h) m) m m) := by
  intro K H L corr
  have add := matEq_trans (matEq_symm (correction_term G K P V d (h+h) m sym nz))
    (matEq_trans (metricGram_congr_matEq (matEq_refl K _ _) corr) (cross_vcat C C _ _ _ _ h h m m))
  have read := matEq_trans (metricGram_congr_matEq (matEq_refl (Γ := Γ) H _ _)
    (matMul_vcat_left x.pos y.negPart V p h d m)) (cross_vcat J C _ _ _ _ p h m m)
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) add) ?_
  exact matEq_trans (matEq_symm (matAdd_assoc _ _ _ m m))
    (matEq_trans (matAdd_congr_matEq (x.split_kernel split ker) (matEq_refl _ _ _)) (matEq_symm read))

theorem exchange_lift (x y : Coordinates n)
    (split : Γ ⊢[PRAAx] x.split x J C G p h d r)
    (first : Γ ⊢[PRAAx] matEq (pairRows G F d (r+h)) (matNeg (x.negativeRows C h d r) (r+h) d)
      (r+h) d)
    (second : Γ ⊢[PRAAx] matEq (pairRows G B d (r+h)) (matNeg (y.negativeRows C h d r) (r+h) d)
      (r+h) d)
    (perp : Γ ⊢[PRAAx] matEq (cross G (signedLists F B d r) V d (r+r) m)
      (zeroMat (r+r) m) (r+r) m)
    (sym : Γ ⊢[PRAAx] symmetric (blockDiagMat C C h h) (h+h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat C C h h) (h+h))) :
    let K := blockDiagMat C C h h
    let H := blockDiagMat J C p h
    let L := matMul (x.exchangeWith y p h d) V (p+h) d m
    let P := lastPair F B d r h
    Γ ⊢[PRAAx] matEq (matMul (x.system y r r d) V (r+r) d m) (zeroMat (r+r) m) (r+r) m ⋏
      matEq (reduced G K P V d (h+h) m) (metricGram H L (p+h) m) m m := by
  ipra_rcases x.frame_correction y first second perp nz as ⟨ker,corr⟩
  exact .andI ker (x.reduced_exchange y split (unstack_zero ker).andE₁ sym nz corr)

#print axioms reduced_exchange
#print axioms exchange_lift

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
