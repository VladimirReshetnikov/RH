import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTraceSimilarity

/-! # Finite lists of power traces over a field

A field-linear similarity preserves every prefix of the block power
traces. Taking the rational trace of each block trace recovers the
ordinary power traces up to the same length. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalBlockTrace

open_ipra
open RationalArgmin (subst_rationalEq)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isRatField subst_isRatField)
open RationalCyclicAction (power subst_power sameTraces)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m h N i E u V W : PTm n}

def sameBlockTraces (A B m h N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (partialTrace (power (Syn.shift A) (Syn.shift m * Syn.shift h) (succ (var 0)))
        (Syn.shift m) (Syn.shift h))
      (partialTrace (power (Syn.shift B) (Syn.shift m * Syn.shift h) (succ (var 0)))
        (Syn.shift m) (Syn.shift h))
      (Syn.shift h) (Syn.shift h))

ipra_subst sameBlockTraces [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_partialTrace,subst_power]

theorem sameBlockTraces.atIndex (tr : Γ ⊢[PRAAx] sameBlockTraces A B m h N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (partialTrace (power A (m*h) (succ i)) m h)
      (partialTrace (power B (m*h) (succ i)) m h) h h := by
  ipra_elim tr at i with [hi] using [sameBlockTraces,subst_matEq,subst_partialTrace,subst_power]

theorem sameBlockTraces.of_similarity (N : PTm n) (field : Γ ⊢[PRAAx] isRatField E u h)
    (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (mb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (sim : Γ ⊢[PRAAx] blockSimilarity E u m h A B V W) :
    Γ ⊢[PRAAx] sameBlockTraces A B m h N := by
  unfold sameBlockTraces
  ipra_enter [_hi] with [field,ma,mb,sim] using [subst_isRatField,subst_isBlockAlgMat,
    subst_blockSimilarity,subst_matEq,subst_partialTrace,subst_power]
  exact blockSimilarity.power_trace _ field ma mb sim

theorem sameBlockTraces.rational_at (tr : Γ ⊢[PRAAx] sameBlockTraces A B m h N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matTrace (power A (m*h) (succ i)) (m*h) ≐
      matTrace (power B (m*h) (succ i)) (m*h) :=
  ipra_chain [trace_partialTrace (power A (m*h) (succ i)) m h,
    matTrace_congr_matEq (sameBlockTraces.atIndex tr hi),
    ← trace_partialTrace (power B (m*h) (succ i)) m h]

theorem sameBlockTraces.rational (tr : Γ ⊢[PRAAx] sameBlockTraces A B m h N)
    (len : Γ ⊢[PRAAx] le (m*h) N) :
    Γ ⊢[PRAAx] sameTraces A B (m*h) := by
  unfold sameTraces
  ipra_enter [hi] with [tr,len] using [subst_sameBlockTraces,subst_rationalEq,subst_matTrace,subst_power]
  exact rationalEq_of_eq (sameBlockTraces.rational_at tr (lt_of_lt_of_le hi len))

#print axioms sameBlockTraces.atIndex
#print axioms sameBlockTraces.of_similarity
#print axioms sameBlockTraces.rational_at
#print axioms sameBlockTraces.rational

end LeanProofs.IPRA.Analysis.RationalBlockTrace
