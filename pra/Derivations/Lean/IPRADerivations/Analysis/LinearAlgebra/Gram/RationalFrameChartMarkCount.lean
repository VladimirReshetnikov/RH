import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeMarkBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkSelection

/-! # One mark bound for a nonempty list of representatives -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn
open FrameChoice (Representative)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i x b n j f g u m : PTm q}
variable {T : Chart q} {U : Representative (q+1)}

def chartCount (C : FrameLattices) (T : Chart q) (g u n : PTm q) :=
  markCount g u T.columns (inst1 C.motion.level T.address) (C.frameSize n T.address)
    n (inst1 C.complement.degree T.address)

theorem basisLift_size {W A X d e : PTm q} (size : Γ ⊢[PRAAx] d ≐ e)
    (ok : Γ ⊢[PRAAx] basisLift W A X e) : Γ ⊢[PRAAx] basisLift W A X d := by
  ipra_rw [size] using [CosetTable.subst_basisLift]
  exact ok

theorem markedRows_bound
    (localRows : Γ ⊢[PRAAx] C.individualRows T U K N x b n j f)
    (marks : Γ ⊢[PRAAx] C.markedRows g u m T U K N x n) :
    Γ ⊢[PRAAx] onRows K N x (Fm.shift (lt m (C.chartCount T g u n))) := by
  have e := (step_of_all localRows).andE₁
  have ref := entry_reference e
  have same := e.andE₂.andE₂.andE₁
  have img := e.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have size := frameSize_shared (Syn.shift n) (C := C) (x := pairT (var 0) (Syn.shift x))
    (z := Syn.shift T.address) same
  have bound := hasMark_lt ref.andE₁ ref.andE₂ (basisLift_size size img.andE₁) (step_of_all marks)
  refine .allI (.impI (.impI ?_))
  simpa only [Fm.shift,chartCount,subst_lt,subst_markCount,frameSize,PTm.subst_add,
    PTm.subst_mul,subst_inst1,Syn.shift] using bound

theorem markedRows_lt
    (localRows : Γ ⊢[PRAAx] C.individualRows T U K N x b n j f)
    (marks : Γ ⊢[PRAAx] C.markedRows g u m T U K N x n)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] lt m (C.chartCount T g u n) := by
  have bound := markedRows_bound localRows marks
  ipra_elim bound at i with [hi,a] using [onRows,subst_inst2]

#print axioms markedRows_lt

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
