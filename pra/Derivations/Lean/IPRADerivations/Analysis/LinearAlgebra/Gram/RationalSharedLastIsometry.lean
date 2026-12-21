import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRetainedWeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderGram

/-! # The shared final columns preserve the border form

The pulled and original frames have the same Gram matrix. Only
the last coordinates contribute to this matrix, so any shared
columns with identity projection on one side give an isometry
on the last coordinates of the other side. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalMatrixDistributivity (matNeg_neg)
open RationalGramPullback (metricGram_id_basis metricGram_pullback)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (bot)
open RationalBlockTriangular (matNeg matNeg_congr_matEq)
open RationalBorderMetric (endBlock pairRows)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (transported_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J D F B X Y V d p r h s N T : PTm n}

namespace RationalBorderMetric

theorem final_coordinates (C R V r h m : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (endBlock C r h) (vcatMat R V r h m) (r+h) m)
      (metricGram C V h m) m m :=
  matEq_symm (metricGram_pullback (matEq_symm (bot R V r h m)) (tail_gram C r h))

theorem shared_final_gram {C U m : PTm n}
    (gram : Γ ⊢[PRAAx] matEq (metricGram J F d (r+h))
      (matNeg (endBlock C r h) (r+h) (r+h)) (r+h) (r+h))
    (back : Γ ⊢[PRAAx] matEq (metricGram J B d (r+h))
      (matNeg (endBlock C r h) (r+h) (r+h)) (r+h) (r+h))
    (last : Γ ⊢[PRAAx] matEq (matMul B (vcatMat Y U r h m) d (r+h) m)
      (matMul F (vcatMat X V r h m) d (r+h) m) d m) :
    Γ ⊢[PRAAx] matEq (metricGram C V h m) (metricGram C U h m) m m := by
  have common := transported_gram J _ B F _ _ d (r+h) m back gram last
  have eval (P W : PTm n) :=
    matEq_trans (RationalMetricGraph.Coordinates.negative_gram (Γ := Γ)
        (endBlock C r h) (vcatMat P W r h m) (r+h) m)
      (matNeg_congr_matEq (final_coordinates C P W r h m))
  have neg := matEq_trans (matEq_symm (eval X V)) (matEq_trans common (eval Y U))
  exact matEq_trans (matEq_symm (matNeg_neg _ m m))
    (matEq_trans (matNeg_congr_matEq neg) (matNeg_neg _ m m))

theorem shared_final_form {C : PTm n}
    (gram : Γ ⊢[PRAAx] matEq (metricGram J F d (r+h))
      (matNeg (endBlock C r h) (r+h) (r+h)) (r+h) (r+h))
    (iso : Γ ⊢[PRAAx] matEq (metricGram J D d d) J d d)
    (map : Γ ⊢[PRAAx] matEq (matMul D B d d (r+h)) F d (r+h))
    (last : Γ ⊢[PRAAx] matEq (matMul B (vcatMat Y (identityMat h) r h h) d (r+h) h)
      (matMul F (vcatMat X V r h h) d (r+h) h) d h) :
    Γ ⊢[PRAAx] matEq (metricGram C V h h) C h h := by
  have back := matEq_trans (matEq_symm (metricGram_pullback (matEq_symm map) iso)) gram
  exact matEq_trans (shared_final_gram gram back last) (metricGram_id_basis C h)

end RationalBorderMetric

namespace RationalMetricGraph.Coordinates

theorem frame_last_isometry (x : Coordinates n)
    (width : Γ ⊢[PRAAx] r ≐ s*h) (fr : Γ ⊢[PRAAx] x.frame F p h r d)
    (row : Γ ⊢[PRAAx] matEq (matMul (pairingWeight T s h)
      (x.productRows N h r d) (r+h) (r+h) d) (pairRows J F d (r+h)) (r+h) d)
    (iso : Γ ⊢[PRAAx] matEq (metricGram J D d d) J d d)
    (map : Γ ⊢[PRAAx] matEq (matMul D B d d (r+h)) F d (r+h))
    (last : Γ ⊢[PRAAx] matEq (matMul B (vcatMat Y (identityMat h) r h h) d (r+h) h)
      (matMul F (vcatMat X V r h h) d (r+h) h) d h) :
    let C := scaleMat (natCode N) T h h
    Γ ⊢[PRAAx] matEq (metricGram C V h h) C h h := by
  have change := reindex_pairing_weight width row
  have gram := matEq_trans (x.product_pairing F change)
    (matNeg_congr_matEq (x.weighted_self (RationalStarAlgebraTraceForm.blockMetric T s h) T N fr))
  exact RationalBorderMetric.shared_final_form gram iso map last

#print axioms frame_last_isometry

end RationalMetricGraph.Coordinates

#print axioms RationalBorderMetric.final_coordinates
#print axioms RationalBorderMetric.shared_final_gram
#print axioms RationalBorderMetric.shared_final_form

end LeanProofs.IPRA.Analysis
