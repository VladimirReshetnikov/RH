import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticePlane
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDirectSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction

/-! # Apply the trace to the distinguished lattice plane -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat)
open RationalBlockPartitions (blocks)
open RationalBlockRank (blockMetric_one)
open RationalBlockTriangular (matMul_blockDiag_vcat matMul_zero_right matEq_hcatMat
  matEq_vcatMat matEq_blockDiagMat matNeg matNeg_congr_matEq zeroMat)
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (trace_append)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N h : PTm n}

def traced (T W h : PTm n) :=
  blocks (zeroMat h h) (matNeg T h h) (matNeg T h h) W h h h h

theorem plane_mul (T W h : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockDiagMat T T h h) (plane W h) (h+h) (h+h) (h+h))
      (traced T (matMul T W h h h) h) (h+h) (h+h) := by
  have neg := matEq_trans (matMul_neg_right (Γ := Γ) T (identityMat h) h h h)
    (matNeg_congr_matEq (matMul_id_right T h h))
  refine matEq_trans (matMul_blockDiag_vcat _ _ _ _ h h (h+h)) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_right _ _ _ h h h h)
      (matEq_hcatMat (matMul_zero_right h h h T) neg)
  exact matEq_trans (matMul_hcat_right _ _ _ h h h h) (matEq_hcatMat neg (matEq_refl _ h h))

theorem trace_plane (T W t h : PTm n) :
    let r := t*h
    let J := blockMetric T t h
    Γ ⊢[PRAAx] matEq (traceForm T (plane W r) (t+t) h)
      (traced J (matMul J W r r r) r) (r+r) (r+r) := by
  intro r J
  have dim : Γ ⊢[PRAAx] (t+t)*h ≐ t*h+t*h := by ipra_ring
  have widths := matMul_congr (.eqRefl (blockMetric T (t+t) h)) (.eqRefl (plane W r)) dim dim dim
  have shape := matMul_congr_left (plane W r) (r+r) (r+r) (r+r) (trace_append (Γ := Γ) T t t h)
  exact matEq_congr widths.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) (matEq_trans shape (plane_mul J W r))

theorem plane_metric (T N h : PTm n) :
    Γ ⊢[PRAAx] matEq (traceForm T (plane (matNeg (border N h) h h) h) (one+one) h)
      (paired T (scaleMat (natCode N) T h h) h) (h+h) (h+h) := by
  have split := trace_append (Γ := Γ) T one one h
  ipra_rw [one_mul h] at split using [subst_matEq,subst_blockDiagMat,subst_blockMetric]
  have j := blockMetric_one (Γ := Γ) T h
  have tr := matEq_trans split (matEq_blockDiagMat j j)
  have dim : Γ ⊢[PRAAx] (one+one)*h ≐ h+h := by ipra_ring
  unfold traceForm
  ipra_rw [dim] using [subst_matEq,subst_matMul,subst_blockMetric]
  let W := matNeg (border N h) h h
  have step := matEq_trans (matMul_congr_left (plane W h) (h+h) (h+h) (h+h) tr) (plane_mul T W h)
  have last := matEq_trans (matMul_neg_right (Γ := Γ) T (border N h) h h h)
    (matNeg_congr_matEq (matEq_trans (scaleMat_mul_left (natCode N) T (identityMat h) h h h)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right T h h))))
  have neg := matEq_refl (Γ := Γ) (matNeg T h h) h h
  exact matEq_trans step (RationalLocalJacobi.matEq_blocks (matEq_refl (zeroMat h h) h h) neg neg last)

theorem change_trace (hn : Γ ⊢[PRAAx] le one N)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat T (matNeg (scaleMat (natCode N) T h h) h h) h h)
      (change P N h) (h+h) (h+h)) (traceForm T (plane (matNeg (border N h) h h) h) (one+one) h)
      (h+h) (h+h) :=
  matEq_trans (change_gram hn norm) (matEq_symm (plane_metric T N h))

#print axioms trace_plane
#print axioms change_trace

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
