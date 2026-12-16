import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction

/-! # Moving a regular scalar from the trace metric to the argument -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockRank (reg_commute)
open RationalKroneckerProduct (matMul_matKron matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg blockMetric traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h W G v T R : PTm n}

theorem trace_scalar (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) (hg : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G)
    (eq : Γ ⊢[PRAAx] matEq T (matMul R W h h h) h h) :
    Γ ⊢[PRAAx] matEq (traceForm T G v h)
      (matMul (traceForm R G v h) (blockMetric W v h) (v*h) (v*h) (v*h)) (v*h) (v*h) := by
  let m := v*h
  let B := blockMetric R v h
  let C := blockMetric W v h
  have prod : Γ ⊢[PRAAx] matEq (matMul B C m m m) (blockMetric T v h) m m :=
    matEq_trans (matMul_matKron (identityMat v) R (identityMat v) W v v v h h h)
      (matKron_congr_matEq (matMul_id_left (identityMat v) v v) (matEq_symm eq))
  exact matEq_trans (matMul_congr_left G m m m (matEq_symm prod))
    (matEq_trans (matMul_assoc B C G m m m m)
      (matEq_trans (matMul_congr_right B m m m (reg_commute alg hw hg))
        (matEq_symm (matMul_assoc B G C m m m m))))

#print axioms trace_scalar

end LeanProofs.IPRA.Analysis.RationalMetricGraph
