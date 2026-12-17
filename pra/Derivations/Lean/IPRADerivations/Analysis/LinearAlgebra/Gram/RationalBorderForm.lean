import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # The Gram matrix of two lists with a matrix added to the final block -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open RationalBlockMatrices (hcatMat blockDiagMat)
open RationalBlockTriangular (matAdd zeroMat)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ}

def bordered (J C W P b p q : PTm n) :=
  matAdd (metricGram J (hcatMat W P b p q) b (p+q))
    (blockDiagMat (zeroMat p p) C p q) (p+q) (p+q)

end LeanProofs.IPRA.Analysis.RationalBorderMetric
