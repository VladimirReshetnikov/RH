import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNumerator

/-! # An integral half of a trace metric from a trace-one scalar -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (matAdd)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integer_identity integer_kron)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram regRep algStar blockMetric traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h v Z x G : PTm n}

theorem trace_half (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (hz : Γ ⊢[PRAAx] isBlockAlgMat E a v v h Z)
    (metric : Γ ⊢[PRAAx] matEq G (traceForm (basisTraceGram E C h) Z v h) (v*h) (v*h))
    (sym : Γ ⊢[PRAAx] matEq (transpose G (v*h) (v*h)) G (v*h) (v*h))
    (tr : Γ ⊢[PRAAx] matEq (matAdd (algStar C h x) x h one) a h one)
    (ig : Γ ⊢[PRAAx] integerMatrix G (v*h)) (ix : Γ ⊢[PRAAx] integerMatrix (regRep E h x) h) :
    let b := v*h
    let H := matMul G (blockMetric (regRep E h x) v h) b b b
    Γ ⊢[PRAAx] integerMatrix H b ⋏ matEq (matAdd (transpose H b b) H b b) G b b := by
  intro b H
  refine trace_split sym ?_ (trace_one v star tr) ig (integer_kron (integer_identity v) ix)
  exact matEq_trans (matMul_congr_right _ b b b metric)
    (matEq_trans (trace_adjoint x star hz) (matMul_congr_left _ b b b (matEq_symm metric)))

#print axioms trace_half

end LeanProofs.IPRA.Analysis.RationalSplitColumn
