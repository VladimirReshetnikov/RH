import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChartProgram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkedSelection

/-! # The mark filter certifies its retained rows inside larger contexts -/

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
variable {T : Chart 1} {U : Representative 2}
variable {A B V M w : PTm 1}

open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)

theorem candidateMark_at (C : FrameLattices) (U : Representative 2) (A B M w : PTm 1)
    (x N : PTm q) (h : T.forms = indexForm V) :
    (formula (C.candidateMark A B M T U zero (var 0) w)).subst ![var 0,Syn.shift x] =
      formula (C.candidateMark (inst1 A x) (inst1 B x) (inst1 M x) (chartAt T x) (repAt U x)
        N x (inst1 w x)) := by
  simp only [candidateMark,formula_hasMarkB,subst_hasMark,row_subst_shift,frameSize,
    PTm.subst_add,PTm.subst_mul,subst_inst1,candidateForm_at _ _ _ _ N h,candidateAction_at]
  rfl

theorem markedRows_program (C : FrameLattices) (K : PTm 2) (U : Representative 2)
    (A B M w : PTm 1) (x N : PTm q) (h : T.forms = indexForm V) :
    Γ ⊢[PRAAx] C.markedRows (inst1 A x) (inst1 B x) (inst1 M x) (chartAt T x) (repAt U x)
      (C.selectMarks K A B M T U zero w) N x (inst1 w x) :=
  markedRows_refine (candidateMark_at C U A B M w x N h)

#print axioms candidateMark_at
#print axioms markedRows_program

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
