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
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (bot)
open RationalBlockTriangular (matNeg matNeg_congr_matEq transpose_identityMat)
open RationalBorderMetric (endBlock pairRows)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing_isometry)
open private matNeg_neg from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {J D F B X Y V d p r h s N T : PTm n}

namespace RationalBorderMetric

theorem final_coordinates (C R V r h m : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (endBlock C r h) (vcatMat R V r h m) (r+h) m)
      (metricGram C V h m) m m := by
  let Z := vcatMat R V r h m
  have eq := metricGram_congr_matEq (matEq_symm (tail_gram (Γ := Γ) C r h)) (matEq_refl Z (r+h) m)
  exact matEq_trans eq (matEq_trans (matEq_symm (metricGram_right_factor C _ Z h (r+h) m))
    (metricGram_congr_matEq (matEq_refl _ _ _) (bot R V r h m)))

theorem shared_final_gram {C U m : PTm n}
    (gram : Γ ⊢[PRAAx] matEq (metricGram J F d (r+h))
      (matNeg (endBlock C r h) (r+h) (r+h)) (r+h) (r+h))
    (back : Γ ⊢[PRAAx] matEq (metricGram J B d (r+h))
      (matNeg (endBlock C r h) (r+h) (r+h)) (r+h) (r+h))
    (last : Γ ⊢[PRAAx] matEq (matMul B (vcatMat Y U r h m) d (r+h) m)
      (matMul F (vcatMat X V r h m) d (r+h) m) d m) :
    Γ ⊢[PRAAx] matEq (metricGram C V h m) (metricGram C U h m) m m := by
  have eval (A P W : PTm n)
      (g : Γ ⊢[PRAAx] matEq (metricGram J A d (r+h))
        (matNeg (endBlock C r h) (r+h) (r+h)) (r+h) (r+h)) :=
    matEq_trans (metricGram_right_factor J A (vcatMat P W r h m) d (r+h) m) (matEq_trans
      (metricGram_congr_matEq g (matEq_refl (vcatMat P W r h m) (r+h) m)) (matEq_trans
        (RationalMetricGraph.Coordinates.negative_gram _ _ (r+h) m)
        (matNeg_congr_matEq (final_coordinates C P W r h m))))
  have move := metricGram_congr_matEq (matEq_refl J d d) (matEq_symm last)
  have neg := matEq_trans (matEq_symm (eval F X V gram)) (matEq_trans move (eval B Y U back))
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
  have back := matEq_trans (pairing_isometry J J D B B d d (r+h) iso)
    (matEq_trans (metricGram_congr_matEq (matEq_refl J d d) map) gram)
  have unit := matEq_trans (matMul_congr_left C h h h (transpose_identityMat (Γ := Γ) h))
    (matMul_id_left C h h)
  have finish := matEq_trans (matMul_congr_left (identityMat h) h h h unit) (matMul_id_right C h h)
  exact matEq_trans (shared_final_gram gram back last) finish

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
