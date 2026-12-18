import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGreedyGram

/-! # Measured Gram determinants in the metric of a linear readout

The Euclidean Gram matrix after measurement is the original metric
Gram matrix. This gives an upper bound with one factor per selected
column and no charge for unused dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq rationalLE)
open RationalDivision (positive rationalEq_symm)
open RationalGreedySubspaceSelection (greedyRank greedyBasis greedy199Param translateBlockBody)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLoewnerAndFischer (positive_determinant_of_positivePivots)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalOrthogonalBasis (positive_of_rationalEq rationalLE_of_rationalEq_left)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U : PTm 2} {G R X m L k N y a : PTm n}

theorem readout_det (B r : PTm n)
    (h : Γ ⊢[PRAAx] matEq (metricGram (identityMat L) R L m) G m m) :
    let W := matMul R B L m r
    Γ ⊢[PRAAx] rationalEq (determinant (matMul (transpose W L r) W r L r) r)
      (determinant (metricGram G B m r) r) := by
  intro W
  have eu := matEq_symm (Γ := Γ) (matMul_congr_left W r L r (matMul_id_right (transpose W L r) r L))
  have cmp := matEq_trans (gram_product (identityMat L) R B L m r)
    (metricGram_congr_matEq h (matEq_refl B m r))
  exact determinant_congr_matEq _ _ _ (matEq_trans eu cmp)

theorem readout_greedy (j : PTm n) (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (hn : Γ ⊢[PRAAx] le one N)
    (iso : Γ ⊢[PRAAx] isometries U G N m y) (cap : Γ ⊢[PRAAx] columnCap G X m k a)
    (h : Γ ⊢[PRAAx] matEq (metricGram (identityMat L) R L m) G m m) :
    let d := greedy199Param G zero X m k y
    let r := greedyRank (translateBlockBody U) G N m k d j
    let B := greedyBasis (translateBlockBody U) G N m k d j
    let W := matMul R B L m r
    let q := determinant (matMul (transpose W L r) W r L r) r
    Γ ⊢[PRAAx] positive q ⋏ rationalLE q (power a r) := by
  intro d r B W q
  have sel := greedy_isometric j sg pg hn iso cap
  have eq := rationalEq_symm (readout_det B r h)
  have pos := positive_determinant_of_positivePivots _ _ (metricGram_symmetric G B m r sg) sel.andE₁
  exact .andI (positive_of_rationalEq pos eq)
    (rationalLE_of_rationalEq_left eq (gram_of_cap sg sel.andE₁ sel.andE₂))

#print axioms readout_det
#print axioms readout_greedy

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
