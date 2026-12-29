import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockPrecision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEigenSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments

/-! # Partial trace over the outer index of a block matrix

Summing the diagonal blocks preserves both regular algebra membership and
local integrality. Pairing this sum with an arbitrary weight D computes
the trace against the block diagonal matrix with D in every slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalBlockTrace

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalFiniteProduct (offset_at)
open RationalAlgebra (add_congr)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_at)
open RationalBlockSchur (blk subst_blk blk_at)
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq matMul_zero_right)
open RationalFiniteSum (sum)
open RationalGaussianRealPart (rational_sum_zero)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_eq_sum matTrace_zero
  matTrace_add matTrace_congr_matEq diagSumBody inst2_diagSumBody)
open RationalMatrixValuation (regular_matSum integral_matSum integralRect_blk)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg blockMetric traceForm subst_traceForm
  blk_traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A E u m h j : PTm n}

private def diagonal : PTm 2 :=
  blk (fstT (var 1)) (var 0) (var 0) (sndT (var 1))

/-- Sum the first m diagonal blocks of size h. -/
def partialTrace (A m h : PTm n) := matSum diagonal m (pairT A h) h

ipra_subst partialTrace [subst_matSum,subst_pairT]

private theorem diagonal_at (A h i : PTm n) :
    Γ ⊢[PRAAx] inst2 diagonal i (pairT A h) ≐ blk A i i h := by
  ipra_eval! [diagonal,subst_blk]

theorem partialTrace_zero (A h : PTm n) :
    Γ ⊢[PRAAx] matEq (partialTrace A zero h) (zeroMat h h) h h :=
  matSum_zero diagonal (pairT A h) h

theorem partialTrace_succ (A i h : PTm n) :
    Γ ⊢[PRAAx] matEq (partialTrace A (succ i) h)
      (matAdd (partialTrace A i h) (blk A i i h) h h) h h :=
  matEq_trans (matSum_succ diagonal i (pairT A h) h)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_of_eq (diagonal_at A h i)))

theorem partialTrace_regular (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) :
    Γ ⊢[PRAAx] inRegAlg E u h (partialTrace A m h) := by
  refine regular_matSum diagonal m (pairT A h) h ?_
  ipra_enter [hi] with [ha] using [subst_isBlockAlgMat,subst_inRegAlg,subst_inst2,subst_pairT]
  ipra_scope i _ _ shifting [A,h]
  ipra_rw [diagonal_at A' h' i] using [subst_inRegAlg]
  exact isBlockAlgMat_at ha hi hi

theorem partialTrace_integral (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) :
    Γ ⊢[PRAAx] integralRect p (partialTrace A m h) h h := by
  refine integral_matSum diagonal m (pairT A h) h hp ?_
  ipra_enter [hi] with [ha] using [subst_integralRect,subst_inst2,subst_pairT]
  ipra_scope i _ _ shifting [A,h]
  ipra_rw [diagonal_at A' h' i] using [subst_integralRect]
  exact integralRect_blk ha hi hi

private theorem diagonal_segment (A i h : PTm n) :
    Γ ⊢[PRAAx] sum (offB diagSumBody) h (pairT (i*h) A) ≐ matTrace (blk A i i h) h := by
  refine Prf.eqSymm (matTrace_eq_sum _ _ _ _ ?_)
  ipra_enter [hj] using [subst_pairT,subst_blk]
  rw [RationalFiniteSum.term]
  refine (offset_at _ _ _ _).eqTrans ?_
  rw [inst2_diagSumBody]
  exact (blk_at _ _ _ _ _ _ hj hj).eqSymm

theorem trace_partialTrace (A m h : PTm n) :
    Γ ⊢[PRAAx] matTrace A (m*h) ≐ matTrace (partialTrace A m h) h := by
  ipra_induct m using [subst_matTrace,subst_partialTrace]
  · refine (RationalSumSegments.sum_congr diagSumBody (zero_mul h) (.eqRefl A)).eqTrans ?_
    exact (rational_sum_zero _ _).eqTrans
      ((matTrace_congr_matEq (partialTrace_zero A h)).eqTrans (matTrace_zero h)).eqSymm
  · ipra_step [ih] using [subst_matTrace,subst_partialTrace]
    ipra_scope i _ _ shifting [A,h]
    refine (RationalSumSegments.sum_congr diagSumBody (succ_mul i h') (.eqRefl A')).eqTrans
      ((RationalSumSegments.split diagSumBody _ _ _).eqTrans ?_)
    exact (add_congr ih (diagonal_segment A' i h')).eqTrans
      ((matTrace_congr_matEq (partialTrace_succ A' i h')).eqTrans (matTrace_add _ _ _)).eqSymm

theorem partialTrace_traceForm (D A : PTm n) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] matEq (partialTrace (traceForm D A m h) j h)
      (matMul D (partialTrace A j h) h h h) h h := by
  ipra_binduct_upto j using [subst_matEq,subst_partialTrace,subst_traceForm,subst_matMul]
  · exact matEq_trans (partialTrace_zero _ _)
      (matEq_symm (matEq_trans (matMul_congr_right D h h h (partialTrace_zero A h))
        (matMul_zero_right h h h D)))
  ipra_step [ih,hi] with [hj] using [subst_matEq,subst_partialTrace,subst_traceForm,subst_matMul]
  have low := le_trans hi hj
  exact ipra_chain matEq_trans [partialTrace_succ _ _ _,
    matAdd_congr_matEq ih (blk_traceForm _ _ _ _ _ _ low low),
    matEq_symm (matMul_add_right _ _ _ _ _ _),
    matEq_symm (matMul_congr_right _ _ _ _ (partialTrace_succ _ _ _))]

theorem trace_blockMetric_mul (D A m h : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul (blockMetric D m h) A (m*h) (m*h) (m*h)) (m*h) ≐
      matTrace (matMul D (partialTrace A m h) h h h) h :=
  (trace_partialTrace (traceForm D A m h) m h).eqTrans
    (matTrace_congr_matEq (partialTrace_traceForm D A (le_refl m)))

#print axioms partialTrace_zero
#print axioms partialTrace_succ
#print axioms partialTrace_regular
#print axioms partialTrace_integral
#print axioms trace_partialTrace
#print axioms partialTrace_traceForm
#print axioms trace_blockMetric_mul

end LeanProofs.IPRA.Analysis.RationalBlockTrace
