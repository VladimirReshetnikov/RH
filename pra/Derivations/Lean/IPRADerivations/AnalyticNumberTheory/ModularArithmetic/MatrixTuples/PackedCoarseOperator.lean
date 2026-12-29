import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseDifference
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFiberTrace

/-! # Coarse matrix tests from a deep trace action

Collect all actions having a prescribed residue at depth one.
For either sign the coarse integral is the trace pairing with
this one normalized matrix sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 19200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalArithmetic (subst_multiply)
open RationalMatrixAlgebra (subst_isEq)
open RationalMatrixAverages (fiberOperator subst_fiberOperator test subst_test)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coarseTag (K : PTm 2) : PTm 2 :=
  let t := fstT (var 1)
  let m := sndT t
  localPack (fstT t) one m m (inst2 K (var 0) (sndT (var 1)))

def coarseOperator (K A : PTm 2) (p d N u c m y X : PTm n) :=
  fiberOperator (coarseTag K) A N (pairT (pairT p d) u) X c m y

ipra_subst coarseOperator [subst_fiberOperator,subst_pairT]

theorem coarseTag_at (K : PTm 2) (p d u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (coarseTag K) i (pairT (pairT p d) u) ≐ localPack p one d d (inst2 K i u) := by
  ipra_eval! [coarseTag,subst_localPack,subst_inst2]

theorem coarseIntegral.trace (K A : PTm 2) (p d N u c U m y X : PTm n) :
    Γ ⊢[PRAAx] coarseIntegral K (traceTable A) p d N u (actionArgs c U m y) X ≐
      test U (coarseOperator K A p d N u c m y X) m := by
  apply fiberOperator.sum_eq
  ipra_enter [_hi] using [subst_inst2,subst_multiply,subst_test,subst_natCode,subst_isEq,
    subst_coarseArgs,subst_actionArgs,subst_pairT]
  ipra_rw [coarseTerms_at,traceTable_at,coarseTag_at] using [subst_multiply,subst_natCode,subst_isEq]

#print axioms coarseTag_at
#print axioms coarseIntegral.trace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
