import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceDetection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTraceSimilarity

/-! # All evaluated signatures agree on a field conjugacy class

Only the two actions must be integral. The change of basis is used
before reduction, to compare the partial traces exactly. The same
argument applies to every requested power of the local reading. -/

set_option autoImplicit false
set_option maxHeartbeats 1310000
set_option maxRecDepth 25500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockTrace (blockSimilarity subst_blockSimilarity)
open RationalCyclicAction (power)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalMatrixValuation (traceSignature traceSignature_ext subst_traceDigit)
open RationalPrimeDivisibility (subst_scalarResidue)
open RationalSplitColumn (rationalEvaluation subst_rationalEvaluation unitBasisEigenrow
  subst_unitBasisEigenrow trace_rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s k E u h L A B V W m : PTm n}

theorem similar_power_readings (L i : PTm n) (field : Γ ⊢[PRAAx] isRatField E u h)
    (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (mb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (sim : Γ ⊢[PRAAx] blockSimilarity E u m h A B V W) :
    Γ ⊢[PRAAx] matTrace (rationalEvaluation m h u L (power A (m*h) i)) m ≐
      matTrace (rationalEvaluation m h u L (power B (m*h) i)) m := by
  have e := blockSimilarity.power_trace i field ma mb sim
  exact ipra_chain [trace_rationalEvaluation m h u L (power A (m*h) i),
    matTrace_congr_matEq (matMul_congr_right (matMul u L h one h) h h h e),
    ← trace_rationalEvaluation m h u L (power B (m*h) i)]

theorem traceSignature_of_similarity (N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (prec : Γ ⊢[PRAAx] le k s)
    (field : Γ ⊢[PRAAx] isRatField E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (mb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (sim : Γ ⊢[PRAAx] blockSimilarity E u m h A B V W) :
    Γ ⊢[PRAAx] traceSignature p k m N (rationalEvaluation m h u L A) ≐
      traceSignature p k m N (rationalEvaluation m h u L B) := by
  apply traceSignature_ext
  ipra_enter [_hi] with [hp,hs,prec,field,row,ia,ib,ma,mb,sim] using [Fermat.subst_prime,
    subst_isRatField,subst_unitBasisEigenrow,subst_integralRect,subst_isBlockAlgMat,
    subst_blockSimilarity,subst_traceDigit,subst_rationalEvaluation]
  ipra_scope i _ _ shifting [L]
  refine (traceDigit_evaluation i hp hs prec field row ia ma).eqTrans
    (Prf.eqTrans ?_ (traceDigit_evaluation i hp hs prec field row ib mb).eqSymm)
  ipra_rw [similar_power_readings L' (succ i) field ma mb sim] using [subst_scalarResidue]

#print axioms similar_power_readings
#print axioms traceSignature_of_similarity

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
