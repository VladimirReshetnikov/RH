import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Separating the final summand of a repeated trace metric -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockMatrices (blockDiagMat)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)
open private matKron_id_succ_blockDiag from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trace_split (T g h : PTm n) :
    Γ ⊢[PRAAx] matEq (blockMetric T (g+one) h)
      (blockDiagMat (blockMetric T g h) T (g*h) h) (g*h+h) (g*h+h) := by
  ipra_rw [←succ_eq_add_one g] using [subst_matEq,subst_blockMetric]
  exact matKron_id_succ_blockDiag T g h

#print axioms trace_split

end LeanProofs.IPRA.Analysis.RationalMetricGraph
