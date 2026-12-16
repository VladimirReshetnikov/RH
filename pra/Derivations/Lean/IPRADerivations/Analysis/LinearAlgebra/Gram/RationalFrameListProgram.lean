import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameProgramTransfer

/-! # Generate the mark test and all its inputs from a common list parameter -/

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

/-- The class index can carry any additional parameters that determine
the source form. The checked test reads the desired mark from the first
component of the list parameter. -/
structure ListProgram where
  chart : Chart 1
  form : PTm 1
  indexed : chart.forms = indexForm form
  representative : Representative 2
  formCode : PTm 1
  actionCode : PTm 1
  width : PTm 1
  base : PTm 2

namespace ListProgram

variable {P : ListProgram}

def keep (P : ListProgram) (C : FrameLattices) :=
  C.selectMarks P.base P.formCode P.actionCode (fstT (var 0)) P.chart P.representative zero P.width

theorem marks (P : ListProgram) (C : FrameLattices) (N : PTm q)
    (w : Γ ⊢[PRAAx] inst1 P.width x ≐ n) (e : Γ ⊢[PRAAx] fstT x ≐ m) :
    Γ ⊢[PRAAx] C.markedRows (inst1 P.formCode x) (inst1 P.actionCode x) m
      (chartAt P.chart x) (repAt P.representative x) (P.keep C) N x n := by
  have a := markedRows_program (Γ := Γ) C P.base P.representative P.formCode P.actionCode
    (fstT (var 0)) P.width x N P.indexed
  have label : Γ ⊢[PRAAx] inst1 (fstT (var 0)) x ≐ m := by
    simpa only [inst1,subst_fstT,Syn.subst_var,Matrix.cons_val_zero] using e
  exact change_width (T := chartAt P.chart x) P.indexed w (change_mark label a)

def checks (P : ListProgram) (C : FrameLattices) (N x G b n j f : PTm q) :=
  let T := chartAt P.chart x
  let U := repAt P.representative x
  let K := P.keep C
  inst1 P.width x ≐ n ⋏ C.words.ranks K N x n ⋏ C.words.bounded K N x G b n f ⋏
    C.individualRows T U K N x b n j f ⋏ C.orderedRows T U K N x b n j f

theorem markedTests_of_checks {G : PTm q} (ok : Γ ⊢[PRAAx] P.checks C N x G b n j f)
    (e : Γ ⊢[PRAAx] fstT x ≐ m) :
    Γ ⊢[PRAAx] C.markedTests (inst1 P.formCode x) (inst1 P.actionCode x) m
      (chartAt P.chart x) (repAt P.representative x) (P.keep C) N x G b n j f := by
  unfold checks at ok
  ipra_rcases ok as ⟨w,ranks,small,rows,orders⟩
  exact .andI ranks (.andI small (.andI rows (.andI (P.marks C N w e) orders)))

#print axioms marks
#print axioms markedTests_of_checks

end ListProgram

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
