import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRelationTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPowerTraces
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationPrecision

/-! # Exact relation traces from finitely many block traces

Use an auxiliary reading at the precision needed to distinguish
the two cleared matrices. The original local test can have much
lower precision. The split prime stays fixed, and the auxiliary
row need not agree with any earlier choice. -/

set_option autoImplicit false
set_option maxHeartbeats 1510000
set_option maxRecDepth 27300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockTrace (sameBlockTraces subst_sameBlockTraces)
open RationalCyclicAction (sameTraces subst_sameTraces)
open RationalMatrixAlgebra
open RationalMatrixHorner (nestingBound subst_nestingBound)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalMatrixValuation (traceSignature traceSignature_ext subst_traceDigit)
open RationalPrimeDivisibility (subst_scalarResidue)
open RationalPrimeSplitting (coef deg subst_coef subst_deg)
open RationalSplitColumn (rationalEvaluation subst_rationalEvaluation unitBasisEigenrow
  trace_rationalEvaluation splitAtEveryPrecision admitsRow admitsRow_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s k E u h L A B m N t : PTm n}

theorem traceSignature_of_blockTraces (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (prec : Γ ⊢[PRAAx] le k s)
    (field : Γ ⊢[PRAAx] isRatField E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (mb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (eq : Γ ⊢[PRAAx] sameBlockTraces A B m h N) :
    Γ ⊢[PRAAx] traceSignature p k m N (rationalEvaluation m h u L A) ≐
      traceSignature p k m N (rationalEvaluation m h u L B) := by
  apply traceSignature_ext
  ipra_enter [hi] with [hp,hs,prec,field,row,ia,ib,ma,mb,eq] using [Fermat.subst_prime,
    subst_isRatField,RationalSplitColumn.subst_unitBasisEigenrow,subst_integralRect,subst_isBlockAlgMat,
    subst_sameBlockTraces,subst_traceDigit,subst_rationalEvaluation]
  ipra_scope i _ _ shifting [m,h,u,L,A,B]
  have e := sameBlockTraces.atIndex eq hi
  have tr := ipra_chain [trace_rationalEvaluation m' h' u' L' (RationalCyclicAction.power A' (m'*h') (succ i)),
    matTrace_congr_matEq (matMul_congr_right (matMul u' L' h' one h') h' h' h' e),
    ← trace_rationalEvaluation m' h' u' L' (RationalCyclicAction.power B' (m'*h') (succ i))]
  refine (traceDigit_evaluation i hp hs prec field row ia ma).eqTrans
    (Prf.eqTrans ?_ (traceDigit_evaluation i hp hs prec field row ib mb).eqSymm)
  ipra_rw [tr] using [subst_scalarResidue]

theorem relation_traces_of_blockTraces (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (split : Γ ⊢[PRAAx] splitAtEveryPrecision p E u h)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (mb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (coeff : Γ ⊢[PRAAx] isBlockAlgMat E u (deg t) one h (coef t))
    (dim : Γ ⊢[PRAAx] le m (succ N)) (long : Γ ⊢[PRAAx] le (nestingBound (m*h) (deg t)) N)
    (eq : Γ ⊢[PRAAx] sameBlockTraces A B m h N) :
    let b := relationScale p h t
    Γ ⊢[PRAAx] sameTraces (clearedMonic b A m h t) (clearedMonic b B m h t) (m*h) := by
  have r := admitsRow_at (succ (relationDepth p m h t A B)) split
  unfold admitsRow at r
  ipra_obtain row := r with [hp,field,ia,ib,ma,mb,coeff,dim,long,eq] using [Fermat.subst_prime,
    subst_isRatField,subst_integralRect,subst_isBlockAlgMat,subst_coef,subst_deg,
    subst_nestingBound,subst_sameBlockTraces,subst_sameTraces,subst_clearedMonic,subst_relationScale,
    RationalSplitColumn.subst_unitBasisEigenrow,subst_relationDepth]
  exact sameTraces_of_relation hp (Common.one_le_succ _) (le_succ_self _) field row ia ib ma mb coeff
    (le_refl _) dim long (traceSignature_of_blockTraces hp (Common.one_le_succ _) (le_succ_self _)
      field row ia ib ma mb eq)

#print axioms traceSignature_of_blockTraces
#print axioms relation_traces_of_blockTraces

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
