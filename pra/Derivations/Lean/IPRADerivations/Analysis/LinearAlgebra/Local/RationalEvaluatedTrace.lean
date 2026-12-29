import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationTranslation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTraceSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Trace after evaluation at a row

The trace of a compressed matrix is the trace of its diagonal
block sum weighted by the rank-one matrix formed from the column
and the row. A difference of two such traces is therefore the
scalar evaluation of one fixed block, independent of the row. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra


open RationalArgmin (rationalEq)
open RationalBlockTrace (partialTrace trace_blockMetric_mul)
open RationalDivision (subtract subtract_congr rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_mul_cyclic matTrace_congr_matEq
  matSub matMul_sub_right matTrace_sub)
open RationalOrthogonalBasis (matTrace_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trace_rationalEvaluation (m h u L A : PTm n) :
    Γ ⊢[PRAAx] matTrace (rationalEvaluation m h u L A) m ≐
      matTrace (matMul (matMul u L h one h) (partialTrace A m h) h h h) h := by
  refine (matTrace_mul_cyclic _ (inject m h u) m (m*h)).eqTrans ?_
  refine (matTrace_congr_matEq (matEq_symm
    (matMul_assoc (inject m h u) (readRow m h L) A (m*h) m (m*h) (m*h)))).eqTrans ?_
  exact (matTrace_congr_matEq (matMul_congr_left A _ _ _ (inject_readRow m h u L))).eqTrans
    (trace_blockMetric_mul _ A m h)

theorem scalarEvaluation_trace (h u L Z : PTm n) :
    Γ ⊢[PRAAx] rationalEq (scalarEvaluation h u L Z)
      (matTrace (matMul (matMul u L h one h) Z h h h) h) := by
  refine rationalEq_trans (rationalEq_symm (matTrace_one (matMul (matMul L Z one h h) u one h one)))
    (rationalEq_of_eq ?_)
  exact (matTrace_mul_cyclic _ _ one h).eqTrans
    (matTrace_congr_matEq (matEq_symm (matMul_assoc u L Z h one h h)))

theorem trace_reading_difference (m h u L A B : PTm n) :
    Γ ⊢[PRAAx] rationalEq
      (scalarEvaluation h u L (matSub (partialTrace A m h) (partialTrace B m h) h h))
      (subtract (matTrace (rationalEvaluation m h u L A) m)
        (matTrace (rationalEvaluation m h u L B) m)) := by
  refine rationalEq_trans (scalarEvaluation_trace h u L _) (rationalEq_of_eq ?_)
  exact ipra_chain [(matTrace_congr_matEq (matMul_sub_right _ _ _ h h h)),matTrace_sub _ _ _,
    ← subtract_congr (trace_rationalEvaluation m h u L A) (trace_rationalEvaluation m h u L B)]

#print axioms trace_rationalEvaluation
#print axioms scalarEvaluation_trace
#print axioms trace_reading_difference

end LeanProofs.IPRA.Analysis.RationalSplitColumn
