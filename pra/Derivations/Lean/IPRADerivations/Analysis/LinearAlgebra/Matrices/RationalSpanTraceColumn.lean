import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExtensionTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTraceColumn

/-! # Trace columns on the ambient regular representation

Move the basis and coordinate reader across each trace. The resulting
column uses the original permutation action on the extended test.
This works for arbitrary tests, even without a commutation law. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEq matEqRow subst_matMul)
open RationalMatrixAverages (traceColumn traceColumn_at subst_traceColumn)
open RationalMatrixTraceAndProjectors (subst_matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalInvariantSubspace

theorem traceColumn_restrict (U : PTm 2) (B L X m r N y : PTm n) :
    Γ ⊢[PRAAx] matEq (traceColumn (action U) N X r (data B L m r y))
      (traceColumn U N (extension B L X m r) m y) N one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_traceColumn,subst_data,subst_extension]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
  refine rationalEq_of_eq ((traceColumn_at (action U) _ _ _ hi).eqTrans
    (Prf.eqTrans ?_ (traceColumn_at U _ _ _ hi).eqSymm))
  ipra_rw [eval_action] using [subst_matTrace,subst_matMul]
  unfold restrict extension
  ipra_mat_trace

#print axioms traceColumn_restrict

end RationalInvariantSubspace

namespace RationalProjectedEnergy.Regular.Span

open RationalInvariantSubspace (extension traceColumn_restrict)

theorem traceColumn_extension (a : Span n) (X : PTm n) :
    Γ ⊢[PRAAx] matEq (traceColumn actions a.N X a.target a.actionCode)
      (traceColumn columnActions a.N (extension a.basis a.reader X a.rows a.target)
        a.rows a.columnActionCode) a.N one :=
  traceColumn_restrict columnActions a.basis a.reader X a.rows a.target a.N a.columnActionCode

#print axioms traceColumn_extension

end RationalProjectedEnergy.Regular.Span
end LeanProofs.IPRA.Analysis
