import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagShear
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagClimb

/-! # Scalar agreement on common shears implies the flag comparisons

Quantify over the two coefficient matrices of a common transformation.
Testing just those built from the kernel and the annihilator recovers
the entire matrix equation at the next block. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockMatrices (subst_hcatMat subst_subMat)
open RationalBlockPartitions (upper lower subst_upper subst_lower)
open RationalBlockTriangular (subst_matNeg)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalInnerInverse (agrees kernel subst_kernel)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (traceTests matEq_of_trace_tests subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U V d j h t : PTm n}

def traceAgainst (A B U d j h : PTm n) :=
  Fm.all (commonShear (Syn.shift A) (Syn.shift B) (Syn.shift U) (var 0)
      (Syn.shift d) (Syn.shift j+Syn.shift h) ⟶
    rationalEq (rootTrace (Syn.shift A) (Syn.shift U) (Syn.shift d) (Syn.shift j) (Syn.shift h))
      (rootTrace (Syn.shift B) (var 0) (Syn.shift d) (Syn.shift j) (Syn.shift h)))

def traceAgreement (A B d j h : PTm n) :=
  Fm.all (traceAgainst (Syn.shift A) (Syn.shift B) (var 0) (Syn.shift d) (Syn.shift j) (Syn.shift h))

ipra_subst traceAgainst [Syn.shift_subst,Syn.subst_shift,subst_commonShear,subst_rationalEq,subst_rootTrace]
ipra_subst traceAgreement [Syn.shift_subst,Syn.subst_shift,subst_traceAgainst]

theorem trace_agreement_at (ok : Γ ⊢[PRAAx] traceAgreement A B d j h)
    (same : Γ ⊢[PRAAx] commonShear A B U V d (j+h)) :
    Γ ⊢[PRAAx] rationalEq (rootTrace A U d j h) (rootTrace B V d j h) := by
  have row : Γ ⊢[PRAAx] traceAgainst A B U d j h := by
    ipra_elim ok at U using [traceAgreement,subst_traceAgainst]
  ipra_elim row at V with [same] using [traceAgainst,subst_commonShear,subst_rationalEq,subst_rootTrace]

theorem agreement_of_traces (ok : Γ ⊢[PRAAx] traceAgreement A B d j h) :
    Γ ⊢[PRAAx] agreement A B d j h := by
  unfold agreement agrees
  apply matEq_of_trace_tests
  unfold traceTests
  ipra_enter [] with [ok] using [subst_traceAgreement,subst_nextRows,subst_kernel,
    test,RationalInnerInverse.annihilator,subst_matSub,subst_matMul,subst_identityMat,
    RationalInnerInverse.subst_inverse,system,subst_hcatMat,subst_matNeg,subst_subMat,
    subst_upper,subst_lower]
  ipra_scope W sh Δ shifting [A,B,d,j,h]
  let w := j'+h'
  let P := kernel (system B' A' d' w w) d' (w+w)
  let L := test A' B' d' w w
  have eq := trace_agreement_at ok (common_shear A' B' W d' w)
  exact rationalEq_trans (rationalEq_of_eq (shear_trace A' (upper w w) P W L d' j' h'))
    (rationalEq_trans eq
      (rationalEq_of_eq (shear_trace B' (lower w w) P W L d' j' h').eqSymm))

def traceComparisons (A B d j h t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    traceAgreement (Syn.shift A) (Syn.shift B) (Syn.shift d)
      (Syn.shift j + var 0 * Syn.shift h) (Syn.shift h))

ipra_subst traceComparisons [Syn.shift_subst,Syn.subst_shift,subst_traceAgreement]

theorem comparisons_of_traces (ok : Γ ⊢[PRAAx] traceComparisons A B d j h t) :
    Γ ⊢[PRAAx] comparisons A B d j h t :=
  .allI (.impI (agreement_of_traces (ok.allOpen.wk.impE Prf.hyp0)))

#print axioms trace_agreement_at
#print axioms agreement_of_traces
#print axioms comparisons_of_traces

end LeanProofs.IPRA.Analysis.RationalTailSystem
