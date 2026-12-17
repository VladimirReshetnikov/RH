import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProductPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalWeightRestriction

/-! # Restrict a weighted pairing to the first columns

If the weight splits at a cut, restricting both frames retains
the first block of the weight and the leading block of the product.
The product itself need not respect the cut. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalBorderedColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (matNeg matNeg_congr_matEq)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph.Coordinates (negative_gram)
open RationalMetricPairing (pairing restrict_pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J F B W M A D d j k : PTm n}

theorem leading_weight (M : PTm n)
    (split : Γ ⊢[PRAAx] matEq W (blockDiagMat A D j k) (j+k) (j+k)) :
    let r := j+k
    Γ ⊢[PRAAx] matEq (metricGram (matMul W M r r r) (initial j k) r j)
      (matMul A (leading M j k) j j j) j j := by
  intro r
  let S := initial j k
  let T := transpose S r j
  have rows := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) T W M j r r r))
    (matEq_trans (matMul_congr_left M _ _ _ (initial_weight split))
      (matMul_assoc A T M j j r r))
  exact matEq_trans (matMul_congr_left S _ _ _ rows)
    (matEq_trans (matMul_assoc A _ S j j r j)
      (matMul_congr_right A _ _ _ (matEq_symm (leading_gram M j k))))

theorem leading_pairing
    (split : Γ ⊢[PRAAx] matEq W (blockDiagMat A D j k) (j+k) (j+k))
    (eq : let r := j+k
          Γ ⊢[PRAAx] matEq (pairing J F B d r) (matNeg (matMul W M r r r) r r) r r) :
    let S := initial j k
    let X := matMul F S d (j+k) j
    let Y := matMul B S d (j+k) j
    Γ ⊢[PRAAx] matEq (pairing J X Y d j) (matNeg (matMul A (leading M j k) j j j) j j) j j := by
  intro S X Y
  let r := j+k
  have change := metricGram_congr_matEq eq (matEq_refl S r j)
  exact matEq_trans (restrict_pairing J F B S d r j)
    (matEq_trans change (matEq_trans (negative_gram _ S r j)
      (matNeg_congr_matEq (leading_weight M split))))

#print axioms leading_weight
#print axioms leading_pairing

end LeanProofs.IPRA.Analysis.RationalBorderedColumns
