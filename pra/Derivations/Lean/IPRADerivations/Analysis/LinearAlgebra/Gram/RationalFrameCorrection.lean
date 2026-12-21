import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackInclusion

/-! # The complementary lift in frame coordinates

Both constraints vanish on columns perpendicular to the signed
lists. The solution of the border equations then reads off exactly
the two negative coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalMatrixDistributivity (matNeg_neg)
open RationalBlockMatrices (vcatMat blockDiagMat)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matMul_vcat_left matEq_vcatMat
  matMul_blockDiag_vcat zeroMat)
open RationalBorderMetric (cross pairRows)
open RationalBorderPairing (pairing_rows)
open RationalCongruenceStack (neg_vcat)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G F B C r h d V m : PTm n}

theorem frame_correction (x y : Coordinates n)
    (first : Γ ⊢[PRAAx] matEq (pairRows G F d (r+h)) (matNeg (x.negativeRows C h d r) (r+h) d)
      (r+h) d)
    (second : Γ ⊢[PRAAx] matEq (pairRows G B d (r+h)) (matNeg (y.negativeRows C h d r) (r+h) d)
      (r+h) d)
    (perp : Γ ⊢[PRAAx] matEq (cross G (signedLists F B d r) V d (r+r) m)
      (zeroMat (r+r) m) (r+r) m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat C C h h) (h+h))) :
    let K := blockDiagMat C C h h
    let P := lastPair F B d r h
    Γ ⊢[PRAAx] matEq (matMul (x.system y r r d) V (r+r) d m) (zeroMat (r+r) m) (r+r) m ⋏
      matEq (RationalBorderMetric.correction G K P V d (h+h) m)
        (vcatMat (matMul x.negPart V h d m) (matMul y.negPart V h d m) h h m) (h+h) m := by
  intro K P
  ipra_rcases x.frame_evaluation V m first as ⟨fx,lx⟩
  ipra_rcases y.frame_evaluation V m second as ⟨fy,ly⟩
  have all := matEq_trans (pairing_rows G _ _ V d r r m) (matEq_vcatMat fx fy)
  refine .andI (matEq_trans (matMul_vcat_left _ _ V r r d m) (matEq_trans (matEq_symm all) perp)) ?_
  have last := matEq_trans (pairing_rows G _ _ V d h h m) (matEq_trans (matEq_vcatMat lx ly)
    (matEq_symm (neg_vcat _ _ h h m)))
  refine cancel_left nz (matEq_trans (RationalBorderMetric.correction_image G K P V d (h+h) m nz) ?_)
  exact matEq_trans (matNeg_congr_matEq last) (matEq_trans (matNeg_neg _ _ _)
    (matEq_symm (matMul_blockDiag_vcat C C _ _ h h m)))

#print axioms frame_correction

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
