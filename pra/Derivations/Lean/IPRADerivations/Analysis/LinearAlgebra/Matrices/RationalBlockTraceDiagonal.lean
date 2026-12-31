import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTraceSum
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.Chain

/-! # Compute a trace from the traces of the diagonal blocks -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalBlockTrace

open_ipra
open RationalArgmin (rationalEq)
open RationalBlockSchur (blk)
open RationalDivision (add_rationalEq_congr rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum term)
open RationalGaussianRealPart (rational_sum_zero)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_zero
  matTrace_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The block traces and the chosen terms need only agree as rationals.
Both sums are normalized and their codes agree exactly. -/
theorem trace_block_sum (f : PTm 2) (x A m h : PTm n)
    (diag : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ rationalEq
      (matTrace (blk (Syn.shift A) (var 0) (var 0) (Syn.shift h)) (Syn.shift h))
      (term f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] matTrace A (m*h) ≐ sum f m x := by
  refine (trace_partialTrace A m h).eqTrans ?_
  ipra_induct_upto m using [subst_matTrace,subst_partialTrace,subst_sum]
  · exact ipra_chain [matTrace_congr_matEq (partialTrace_zero A h), matTrace_zero h,
      ← rational_sum_zero f x]
  · ipra_step [ih,hi] using [subst_matTrace,subst_partialTrace,subst_sum]
    ipra_scope i _ _ shifting [A,h,x]
    exact ipra_chain [
      matTrace_congr_matEq (partialTrace_succ A' i h'),
      matTrace_add _ _ _,
      add_rationalEq_congr (rationalEq_of_eq ih) (diag.allOpen.wk.wk.impE hi),
      ← RationalFiniteSum.sum_succ f i x']

#print axioms trace_block_sum

end LeanProofs.IPRA.Analysis.RationalBlockTrace
