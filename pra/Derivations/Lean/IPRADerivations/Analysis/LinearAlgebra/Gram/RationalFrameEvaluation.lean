import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRetractedPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSignedHalves
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartPairRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameRowTransport

/-! # Evaluate the two blocks of a frame pairing

The signed initial columns read the constraints. The final columns
read the negative coordinates with the opposite sign and weight C. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockPartitions (top bot)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matMul_vcat_left matEq_vcatMat)
open RationalBorderMetric (cross pairRows cross_on_span initial_transpose inclusion_transpose transport_rows)
open RationalBorderedColumns (initial first_columns)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram transpose_matNeg)
open private neg_product from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual

variable {n : ℕ} {Γ : List (Fm PTm n)} {G F C r h d X B : PTm n}

theorem negative_transport (x : Coordinates n) (p : PTm n)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G X d d) G d d)
    (map : Γ ⊢[PRAAx] matEq (matMul X B d d (r+h)) F d (r+h))
    (rows : Γ ⊢[PRAAx] matEq (pairRows G F d (r+h)) (matNeg (x.negativeRows C h d r) (r+h) d)
      (r+h) d) :
    let y := x.compose X p h d r
    Γ ⊢[PRAAx] matEq (pairRows G B d (r+h)) (matNeg (y.negativeRows C h d r) (r+h) d) (r+h) d := by
  refine matEq_trans (matEq_symm (transport_rows iso map)) (matEq_trans
    (matMul_congr_left X _ _ _ rows) (matEq_trans (matMul_neg_left _ _ _ _ _) ?_))
  exact matNeg_congr_matEq (matEq_trans (matMul_vcat_left _ _ X r h d d)
    (matEq_vcatMat (matEq_refl _ _ _) (matMul_assoc C x.negPart X h h d d)))

theorem frame_evaluation (x : Coordinates n) (V m : PTm n)
    (rows : Γ ⊢[PRAAx] matEq (pairRows G F d (r+h)) (matNeg (x.negativeRows C h d r) (r+h) d)
      (r+h) d) :
    Γ ⊢[PRAAx] matEq (cross G (signedColumns F d r) V d r m) (matMul x.constraint V r d m) r m ⋏
      matEq (cross G (matMul F (inclusion r h) d (r+h) h) V d h m)
        (matNeg (matMul C (matMul x.negPart V h d m) h h m) h m) h m := by
  let D := x.negativeRows C h d r
  let Z := matNeg (initial r h) (r+h) r
  have sel := matEq_trans (matMul_neg_right (Γ := Γ) F (initial r h) d (r+h) r)
    (matNeg_congr_matEq (first_columns F d r h))
  have adj := matEq_trans (transpose_matNeg (Γ := Γ) (initial r h) (r+h) r)
    (matNeg_congr_matEq (initial_transpose r h))
  have head := matEq_trans (matMul_congr_left _ _ _ _ adj) (matEq_trans
    (matMul_congr_right _ _ _ _ rows) (matEq_trans (neg_product _ D r (r+h) d) (top _ _ r h d)))
  have last := matEq_trans (matMul_congr_left _ _ _ _ (inclusion_transpose (Γ := Γ) r h))
    (matEq_trans (matMul_congr_right _ _ _ _ rows) (matEq_trans
      (matMul_neg_right _ D h (r+h) d) (matNeg_congr_matEq (bot _ _ r h d))))
  refine .andI (matEq_trans (cross_on_span G V m sel) (matEq_trans
    (matEq_symm (matMul_assoc (transpose Z (r+h) r) _ V r (r+h) d m))
    (matMul_congr_left V _ _ _ head))) ?_
  have full := matEq_refl (Γ := Γ) (matMul F (inclusion r h) d (r+h) h) d h
  refine matEq_trans (cross_on_span G V m full) (matEq_trans
    (matEq_symm (matMul_assoc _ _ V h (r+h) d m)) (matEq_trans (matMul_congr_left V _ _ _ last) ?_))
  exact matEq_trans (matMul_neg_left _ V h d m) (matNeg_congr_matEq (matMul_assoc C x.negPart V h h d m))

#print axioms negative_transport
#print axioms frame_evaluation

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
