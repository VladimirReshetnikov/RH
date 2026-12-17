import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProductPairing

/-! # Cancellation of the final block on the retained frame

The weight on the initial coordinates is arbitrary. Only the
negative last weight and the scale of the product rows contribute. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockPartitions (lower block_rows)
open RationalBlockTriangular (zeroMat matNeg matAdd matAdd_comm matAdd_neg_cancel matAdd_congr_matEq
  matMul_blockDiag_vcat matEq_vcatMat matEq_hcatMat matMul_zero_right transpose_identityMat
  matNeg_congr_matEq)
open RationalBorderedColumns (extend initial)
open RationalImageIntersection (directSum_pairing)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open private null_form from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHalfBorder
open private neg_product from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual

variable {n : ℕ} {Γ : List (Fm PTm n)} {F J N T A d p r j k h : PTm n}

namespace RationalBorderMetric

theorem restrict_endBlock (C I r j h : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (endBlock C r h) (RationalBorderedColumns.extend I r j h) (r+h) (j+h))
      (endBlock C j h) (j+h) (j+h) := by
  have unit := matEq_trans (matMul_congr_left C h h h (transpose_identityMat (Γ := Γ) h))
    (matMul_id_left C h h)
  have last := matEq_trans (matMul_congr_left (identityMat h) h h h unit) (matMul_id_right C h h)
  exact matEq_trans (directSum_pairing (null_form I I r j) last)
    (matEq_symm (block_rows _ _ j h))

end RationalBorderMetric

namespace RationalMetricGraph.Coordinates

open RationalBorderMetric (endBlock restrict_endBlock pairRows)

theorem weighted_self (x : Coordinates n) (A T N : PTm n)
    (fr : Γ ⊢[PRAAx] x.frame F p h r d) :
    let q := r+h
    let H := blockDiagMat A (matNeg T h h) r h
    Γ ⊢[PRAAx] matEq (matMul H (x.products F N h r d) q q q)
      (endBlock (scaleMat (natCode N) T h h) r h) q q := by
  intro q H
  let C := scaleMat (natCode N) T h h
  let V := matMul x.negPart F h d q
  have top := matEq_trans (matMul_congr_right A r r q fr.andE₂.andE₁)
    (matMul_zero_right r r q A)
  have last := matEq_trans fr.andE₂.andE₂ (matEq_symm (last_reader r h))
  have shift := matEq_trans (scaleMat_mul_left (Γ := Γ) (natCode N) T V h h q)
    (matEq_symm (scaleMat_mul_right (natCode N) T V h h q))
  have bottom := matEq_trans (neg_product T (scaleMat (natCode N) V h q) h h q)
    (matEq_trans shift (matMul_congr_right C h h q last))
  have tail := matEq_trans (matMul_hcat_right (Γ := Γ) C (zeroMat h r) (identityMat h) h h r h)
    (matEq_hcatMat (matMul_zero_right h h r C) (matMul_id_right C h h))
  have rows := matEq_vcatMat (matEq_trans top (matEq_symm (RationalBorderPairing.hcat_zero r r h)))
    (matEq_trans bottom tail)
  exact matEq_trans (matMul_blockDiag_vcat A (matNeg T h h) _ _ r h q)
    (matEq_trans rows (matEq_symm (block_rows (zeroMat r r) C r h)))

theorem retained_self (x : Coordinates n)
    (fr : Γ ⊢[PRAAx] x.frame F p h (j+k) d)
    (row : Γ ⊢[PRAAx] matEq (matMul (blockDiagMat A (matNeg T h h) (j+k) h)
      (x.productRows N h (j+k) d) (j+k+h) (j+k+h) d) (pairRows J F d (j+k+h)) (j+k+h) d) :
    let W := retainedFrame F d j k h
    let C := scaleMat (natCode N) T h h
    Γ ⊢[PRAAx] matEq (matAdd (metricGram J W d (j+h)) (endBlock C j h) (j+h) (j+h))
      (zeroMat (j+h) (j+h)) (j+h) (j+h) := by
  intro W C
  let S := extend (initial j k) (j+k) j h
  have block := matEq_trans (metricGram_congr_matEq (x.weighted_self A T N fr)
    (matEq_refl S (j+k+h) (j+h))) (restrict_endBlock C (initial j k) (j+k) j h)
  have value := matEq_trans (x.retained_pairing F row) (matNeg_congr_matEq block)
  exact matEq_trans (matAdd_comm _ _ _ _) (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ _ _) value) (matAdd_neg_cancel _ _ _))

#print axioms weighted_self
#print axioms retained_self

end RationalMetricGraph.Coordinates

#print axioms RationalBorderMetric.restrict_endBlock

end LeanProofs.IPRA.Analysis
