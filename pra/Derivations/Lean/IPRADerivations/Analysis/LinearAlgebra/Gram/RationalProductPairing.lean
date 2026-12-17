import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphModel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalListHalves
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHalfBorder

/-! # Read a restricted mixed pairing from the original product rows -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matMul_vcat_left matEq_vcatMat)
open RationalBorderMetric (pairRows)
open RationalBorderScale (border)
open RationalBorderedColumns (extend initial)
open RationalKernelProduct (scalar_rows)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing)
open RationalLiftChainExchange (metricGram_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J F D d r h N j k : PTm n}

theorem RationalMetricPairing.restrict_pairing (J F B S d r q : PTm n) :
    Γ ⊢[PRAAx] matEq (pairing J (matMul F S d r q) (matMul B S d r q) d q)
      (metricGram (pairing J F B d r) S r q) q q := by
  let U := transpose S r q
  have adj := matEq_trans (matMul_congr_left J q d d (transpose_matMul (Γ := Γ) F S d r q))
    (matMul_assoc U (transpose F d r) J q r d d)
  refine matEq_trans (matMul_congr_left _ _ _ _ adj) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ B S q d r q))
    (matMul_congr_left S _ _ _ (matMul_assoc U _ B q r d r))

namespace RationalMetricGraph.Coordinates

theorem product_rows_apply (x : Coordinates n) (B N h r d : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (x.productRows N h r d) B (r+h) d (r+h))
      (matNeg (x.products B N h r d) (r+h) (r+h)) (r+h) (r+h) := by
  let L := matMul (border N h) x.negPart h h d
  have scale := matEq_trans (matMul_assoc (Γ := Γ) (border N h) x.negPart B h h d (r+h))
    (scalar_rows N _ (r+h) h)
  refine matEq_trans (matMul_neg_left _ B (r+h) d (r+h)) (matNeg_congr_matEq ?_)
  exact matEq_trans (matMul_vcat_left x.constraint _ B r h d (r+h))
    (matEq_vcatMat (matEq_refl _ _ _) (matEq_trans (matMul_neg_left L B h d (r+h))
      (matNeg_congr_matEq scale)))

theorem product_pairing (x : Coordinates n) (B : PTm n)
    (row : Γ ⊢[PRAAx] matEq (matMul D (x.productRows N h r d) (r+h) (r+h) d)
      (pairRows J F d (r+h)) (r+h) d) :
    let q := r+h
    Γ ⊢[PRAAx] matEq (pairing J F B d q)
      (matNeg (matMul D (x.products B N h r d) q q q) q q) q q := by
  intro q
  exact matEq_trans (matMul_congr_left B q d q (matEq_symm row)) (matEq_trans
    (matMul_assoc D _ B q q d q) (matEq_trans
      (matMul_congr_right D q q q (x.product_rows_apply B N h r d)) (matMul_neg_right _ _ q q q)))

theorem retained_pairing (x : Coordinates n) (B : PTm n)
    (row : Γ ⊢[PRAAx] matEq (matMul D (x.productRows N h (j+k) d) (j+k+h) (j+k+h) d)
      (pairRows J F d (j+k+h)) (j+k+h) d) :
    let q := j+k+h
    let S := extend (initial j k) (j+k) j h
    let Z := matMul D (x.products B N h (j+k) d) q q q
    Γ ⊢[PRAAx] matEq (pairing J (retainedFrame F d j k h) (retainedFrame B d j k h) d (j+h))
      (matNeg (metricGram Z S q (j+h)) (j+h) (j+h)) (j+h) (j+h) := by
  intro q S Z
  have eq := metricGram_congr_matEq (x.product_pairing B row) (matEq_refl S q (j+h))
  exact matEq_trans (RationalMetricPairing.restrict_pairing J F B S d q (j+h))
    (matEq_trans eq (negative_gram Z S q (j+h)))

#print axioms product_rows_apply
#print axioms product_pairing
#print axioms retained_pairing

end RationalMetricGraph.Coordinates

#print axioms RationalMetricPairing.restrict_pairing

end LeanProofs.IPRA.Analysis
