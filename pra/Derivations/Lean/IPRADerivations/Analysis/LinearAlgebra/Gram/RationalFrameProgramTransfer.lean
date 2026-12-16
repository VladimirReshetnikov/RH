import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameProgramMarks

/-! # Replace the computed width and mark by their values on a frame list -/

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

open OrbitMap (coordinateAction subst_frameScalars subst_restrictAction)
open RationalPositiveDefiniteInverse (subst_ratInv)

theorem change_mark {m' : PTm q} (e : Γ ⊢[PRAAx] m ≐ m')
    (marks : Γ ⊢[PRAAx] C.markedRows g u m T U K N x n) :
    Γ ⊢[PRAAx] C.markedRows g u m' T U K N x n := by
  have h := step_of_all marks
  refine .allI (.impI (.impI ?_))
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁
    (.andI h.andE₂.andE₂.andE₂.andE₁ (h.andE₂.andE₂.andE₂.andE₂.eqTrans e.shift.wk.wk))))

theorem change_width {w : PTm q} {V : PTm 1} (h : T.forms = indexForm V)
    (e : Γ ⊢[PRAAx] w ≐ n) (marks : Γ ⊢[PRAAx] C.markedRows g u m T U K N x w) :
    Γ ⊢[PRAAx] C.markedRows g u m T U K N x n := by
  rw [markedRows_eq] at marks ⊢
  have row := step_of_all marks
  refine .allI (.impI (.impI ?_))
  have size : Γ.map Fm.shift ⊢[PRAAx] Syn.shift w ≐ Syn.shift n := e.shift
  unfold Syn.shift at size
  simp only [candidateMark,formula_hasMarkB,candidateForm,h,indexForm_at,candidateAction,
    transportedAction,frameSize,Syn.shift,coordinateAction,Coordinates.action,subst_frameScalars,
    subst_restrictAction,subst_evaluator,PTm.subst_mul,subst_inst1] at row ⊢
  ipra_rw [← size.wk.wk] using [subst_hasMark,subst_metric,subst_ratInv,subst_restrictAction,
    subst_frameScalars,subst_evaluator]
  exact row

#print axioms change_mark
#print axioms change_width

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
