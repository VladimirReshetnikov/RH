import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneMetric

/-! # Extend the plane basis by the unchanged positive coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat blockDiagMat_mul)
open RationalBlockTriangular (matEq_blockDiagMat transpose_blockDiagMat matNeg)
open RationalBorderScale (border)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_id_basis)
open RationalLocalInversion (scaleMat)
open RationalLocalJacobi (blockDiagMat_assoc matEq_dim_congr)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (trace_split trace_direct_sum)
open RationalStarAlgebraTraceForm (blockMetric traceForm subst_traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N h : PTm n}

theorem gram_sum (A B X Y p q : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat A B p q) (blockDiagMat X Y p q) (p+q) (p+q))
      (blockDiagMat (metricGram A X p p) (metricGram B Y q q) p q) (p+q) (p+q) := by
  have product := matEq_trans (matMul_congr_left (Γ := Γ) (blockDiagMat A B p q)
    (p+q) (p+q) (p+q) (transpose_blockDiagMat X Y p q))
    (blockDiagMat_mul _ _ A B p q)
  exact matEq_trans (matMul_congr_left _ _ _ _ product) (blockDiagMat_mul _ _ X Y p q)

def middleChange (P N k h : PTm n) :=
  blockDiagMat (identityMat k) (change P N h) k (h+h)

theorem middle_gram (s : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let k := s*h
    let C := matNeg (scaleMat (natCode N) T h h) h h
    let d := k+(h+h)
    Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat (blockMetric T (s+one) h) C (k+h) h)
      (middleChange P N k h) d d) (traceForm T (middle N k h) (s+(one+one)) h) d d := by
  intro k C d
  let J := blockMetric T s h
  let L := plane (matNeg (border N h) h h) h
  have eq := add_assoc (Γ := Γ) k h h
  have part := matEq_blockDiagMat (trace_split (Γ := Γ) T s h) (matEq_refl C h h)
  have split := matEq_dim_congr eq eq (matEq_trans part (blockDiagMat_assoc J T C k h h))
  have tr := trace_direct_sum (Γ := Γ) T (identityMat k) L s (one+one) h
  have dim : Γ ⊢[PRAAx] (one+one)*h ≐ h+h := by ipra_ring
  ipra_rw [dim] at tr using [subst_matEq,subst_blockDiagMat,subst_traceForm]
  refine matEq_trans (metricGram_congr_matEq split (matEq_refl _ d d)) ?_
  refine matEq_trans (gram_sum J _ _ _ k (h+h)) (matEq_trans ?_ (matEq_symm tr))
  exact matEq_blockDiagMat (matEq_trans (metricGram_id_basis J k) (matEq_symm (matMul_id_right J k k)))
    (change_trace hn norm)

#print axioms gram_sum
#print axioms middle_gram

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
