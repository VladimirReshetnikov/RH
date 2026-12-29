import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEvaluatedTrace
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScalarDetection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Recovering a rational trace from a single evaluation

A bound computed entirely from two rational matrices suffices to
detect disagreement. In particular it can be fixed before choosing
the local row, even if the row depends on the requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 985000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockTrace (partialTrace subst_partialTrace partialTrace_regular partialTrace_integral
  trace_partialTrace)
open RationalDivision (subtract)
open RationalLocalInversion (clearMatExp subst_clearMatExp)
open RationalMatrixAlgebra (integralRect matEq)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matSub subst_matSub
  integralRect_matSub matEq_of_matSub_zero)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalPrimeSumFloor (atLeast floor_of_equal)
open RationalPrimeValuationOrder (atLeast_mono)
open RationalStarAlgebraTraceForm (inRegAlg_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s k E u h L m A B : PTm n}

def traceDepth (p m h A B : PTm n) :=
  clearMatExp p (ratInv (matSub (partialTrace A m h) (partialTrace B m h) h h) h) h h + one

ipra_subst traceDepth [subst_clearMatExp,subst_ratInv,subst_matSub,subst_partialTrace]

theorem partialTrace_of_readings (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (mb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (depth : Γ ⊢[PRAAx] le (traceDepth p m h A B) k) (prec : Γ ⊢[PRAAx] le k s)
    (same : Γ ⊢[PRAAx] atLeast p (ZT.ofNat k)
      (subtract (matTrace (rationalEvaluation m h u L A) m)
        (matTrace (rationalEvaluation m h u L B) m))) :
    Γ ⊢[PRAAx] matEq (partialTrace A m h) (partialTrace B m h) h h := by
  have iz := integralRect_matSub hp (partialTrace_integral hp ia) (partialTrace_integral hp ib)
  have mem := inRegAlg_sub (partialTrace_regular ma) (partialTrace_regular mb)
  have low := floor_of_equal _ _ _ _ hp (trace_reading_difference m h u L A B) same
  exact matEq_of_matSub_zero (scalarEvaluation_zero hp field row iz mem (le_refl _)
    (le_trans depth prec) (atLeast_mono (ZT.ofNat_le depth) low))

theorem trace_of_partialTrace (e : Γ ⊢[PRAAx] matEq (partialTrace A m h) (partialTrace B m h) h h) :
    Γ ⊢[PRAAx] matTrace A (m*h) ≐ matTrace B (m*h) :=
  ipra_chain [trace_partialTrace A m h,matTrace_congr_matEq e,← trace_partialTrace B m h]

#print axioms partialTrace_of_readings
#print axioms trace_of_partialTrace

end LeanProofs.IPRA.Analysis.RationalSplitColumn
