import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceModelSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneMetric

/-! # Put the trace weights on just the constraint half of the hyperbolic pairs -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (blockDiagMat hcatMat)
open RationalBlockTriangular (matNeg zeroMat matEq_vcatMat matEq_hcatMat matNeg_congr_matEq
  matMul_zero_left matMul_zero_right matMul_vcat_left matMul_blockDiag_vcat
  matEq_blockDiagMat transpose_blockDiagMat transpose_identityMat)
open RationalLiftChainExchange (matMul_congr_matEq)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalLocalLattice (matMul_hcat_blockDiag matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (trace_symmetric)
open RationalMetricGraph.Coordinates (hyper)
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose)
open RationalStarAlgebraTraceForm (blockMetric traceForm)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T J h r : PTm n}

theorem hyper_gram (sj : Γ ⊢[PRAAx] symmetric J r) :
    let V := blockDiagMat J (identityMat r) r r
    Γ ⊢[PRAAx] matEq (metricGram (hyper r) V (r+r) (r+r))
      (traced J (zeroMat r r) r) (r+r) (r+r) := by
  intro V
  let I := identityMat r
  let Z := zeroMat r r
  let B := matNeg I r r
  let K := matNeg J r r
  have adj := matEq_trans (transpose_blockDiagMat (Γ := Γ) J I r r)
    (matEq_blockDiagMat (symmetric_to_matEq_transpose sj) (transpose_identityMat r))
  have top := matEq_trans (matMul_hcat_blockDiag (Γ := Γ) Z B J I r r r)
    (matEq_hcatMat (matMul_zero_left r r r J) (matMul_id_right B r r))
  have neg := matEq_trans (matMul_neg_left (Γ := Γ) I J r r r) (matNeg_congr_matEq (matMul_id_left J r r))
  have bot := matEq_trans (matMul_hcat_blockDiag (Γ := Γ) B Z J I r r r)
    (matEq_hcatMat neg (matMul_id_right Z r r))
  have rows := matEq_trans (matMul_vcat_left _ _ V r r (r+r) (r+r)) (matEq_vcatMat top bot)
  refine matEq_trans (matMul_assoc _ _ _ (r+r) (r+r) (r+r) (r+r)) ?_
  refine matEq_trans (matMul_congr_matEq adj rows) ?_
  refine matEq_trans (matMul_blockDiag_vcat J I _ _ r r (r+r)) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_right J Z B r r r r)
      (matEq_hcatMat (matMul_zero_right r r r J) (matEq_trans (matMul_neg_right J I r r r)
        (matNeg_congr_matEq (matMul_id_right J r r))))
  exact matMul_id_left (hcatMat K Z r r r) r (r+r)

theorem hyper_trace (t : PTm n) (st : Γ ⊢[PRAAx] symmetric T h) :
    let r := t*h
    let V := blockDiagMat (blockMetric T t h) (identityMat r) r r
    Γ ⊢[PRAAx] matEq (metricGram (hyper r) V (r+r) (r+r))
      (traceForm T (hyper r) (t+t) h) (r+r) (r+r) := by
  intro r V
  let J := blockMetric T t h
  have tr := trace_plane (Γ := Γ) T (zeroMat r r) t h
  have last := matMul_zero_right (Γ := Γ) r r r J
  have neg := matEq_refl (Γ := Γ) (matNeg J r r) r r
  exact matEq_trans (hyper_gram (trace_symmetric t st))
    (matEq_symm (matEq_trans tr (RationalLocalJacobi.matEq_blocks
      (matEq_refl (zeroMat r r) r r) neg neg last)))

#print axioms hyper_gram
#print axioms hyper_trace

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
