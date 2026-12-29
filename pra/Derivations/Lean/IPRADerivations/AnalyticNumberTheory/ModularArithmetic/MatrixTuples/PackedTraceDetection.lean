import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationPowers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalAgreement
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTraceDetection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSignature
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockKrylov
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalTraceDeterminant

/-! # Recovering power traces from the evaluated signature

One residue of an evaluated power trace suffices at a depth computed
from the two original powers. Maximizing over the first m·h powers
gives a single bound independent of the choice of local row. -/

set_option autoImplicit false
set_option maxHeartbeats 1510000
set_option maxRecDepth 26300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RangeMaximum (mx subst_mx le_mx)
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockKrylov (power_block)
open RationalCyclicAction (power subst_power power_integral sameTraces)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_one)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalMatrixValuation (trace_integral traceDigit traceDigit_eq traceResidue_eq_of_modAt
  traceSignature subst_traceSignature congrAt lowerAt)
open RationalPrimeDivisibility (scalarResidue agreement_of_scalar_residue_eq atLeast_of_sDivisible)
open RationalSplitColumn (rationalEvaluation subst_rationalEvaluation unitBasisEigenrow
  subst_unitBasisEigenrow traceDepth subst_traceDepth partialTrace_of_readings trace_of_partialTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s k E u h L A B m i N : PTm n}

def powerDepth (p m h A B i : PTm n) :=
  traceDepth p m h (power A (m*h) (succ i)) (power B (m*h) (succ i))

ipra_subst powerDepth [subst_traceDepth,subst_power]

private def depthBody : PTm 2 :=
  let z := fstT (var 1)
  let w := sndT (var 1)
  powerDepth (fstT z) (fstT (sndT z)) (sndT (sndT z)) (fstT w) (sndT w) (var 0)

def readingDepth (p m h A B : PTm n) :=
  mx depthBody (m*h) (pairT (pairT p (pairT m h)) (pairT A B))

ipra_subst readingDepth [subst_mx,subst_pairT]

theorem powerDepth_le (p A B : PTm n) (hi : Γ ⊢[PRAAx] lt i (m*h)) :
    Γ ⊢[PRAAx] le (powerDepth p m h A B i) (readingDepth p m h A B) := by
  refine le_congr ?_ (.eqRefl _) (le_mx depthBody (x := pairT (pairT p (pairT m h)) (pairT A B)) hi)
  ipra_eval! [depthBody,subst_powerDepth]

theorem traceDigit_evaluation (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (prec : Γ ⊢[PRAAx] le k s)
    (field : Γ ⊢[PRAAx] isRatField E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) :
    Γ ⊢[PRAAx] traceDigit p k m (rationalEvaluation m h u L A) i ≐
      scalarResidue p k (matTrace (rationalEvaluation m h u L (power A (m*h) (succ i))) m) := by
  have iv := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ia
  have iz := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ (power_integral _ _ _ (succ i) hp ia)
  have e := rationalEvaluation_scaled_power (succ i) hp hs field.andE₁ row ia ma (integral_one p hp)
  have link := congrAt hp e (matEq_symm (scaleMat_one _ _ _))
    (rationalEvaluation_congr m h u L (scaleMat_one _ _ _))
  exact traceResidue_eq_of_modAt hp (power_integral _ _ _ (succ i) hp iv) iz (lowerAt prec link)

theorem sameTraces_of_readings (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (prec : Γ ⊢[PRAAx] le k s)
    (field : Γ ⊢[PRAAx] isRatField E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (mb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (deep : Γ ⊢[PRAAx] le (readingDepth p m h A B) k) (len : Γ ⊢[PRAAx] le (m*h) N)
    (e : Γ ⊢[PRAAx] traceSignature p k m N (rationalEvaluation m h u L A) ≐
      traceSignature p k m N (rationalEvaluation m h u L B)) :
    Γ ⊢[PRAAx] sameTraces A B (m*h) := by
  unfold sameTraces
  ipra_enter [hi] with [hp,hs,prec,field,row,ia,ib,ma,mb,deep,len,e] using [Fermat.subst_prime,
    subst_isRatField,subst_unitBasisEigenrow,subst_integralRect,subst_isBlockAlgMat,
    subst_readingDepth,subst_traceSignature,subst_rationalEvaluation]
  ipra_scope j _ _ shifting [A,B,p]
  have digit := traceDigit_eq hp (lt_of_lt_of_le hi len) e
  have r := ipra_chain [← traceDigit_evaluation j hp hs prec field row ia ma,digit,
    traceDigit_evaluation j hp hs prec field row ib mb]
  have xa := power_integral _ _ _ (succ j) hp ia
  have xb := power_integral _ _ _ (succ j) hp ib
  have z := agreement_of_scalar_residue_eq hp
    (trace_integral hp (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ xa))
    (trace_integral hp (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ xb)) r
  exact rationalEq_of_eq (trace_of_partialTrace (partialTrace_of_readings hp field row xa xb
    (power_block _ field.andE₁.andE₁ ma) (power_block _ field.andE₁.andE₁ mb)
    (le_trans (powerDepth_le p' A' B' hi) deep) prec (atLeast_of_sDivisible hp z)))

#print axioms powerDepth_le
#print axioms traceDigit_evaluation
#print axioms sameTraces_of_readings

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
