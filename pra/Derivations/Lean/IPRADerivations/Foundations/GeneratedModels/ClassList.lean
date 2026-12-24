import IPRADerivations.Foundations.GeneratedModels.FirstCoverCode
import IPRADerivations.Foundations.GeneratedModels.FirstPreimage

/-! # Representatives and labels from a finite list and a comparison test -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

structure ClassList where
  count : PTm 1
  rows : PTm 2
  test : PTm 3

namespace ClassList

def read (U : PTm 2) (i : PTm 1) := inst2 U i (var 0)

def Rel (C : ClassList) (M : PRAModel) (x : M.V) (v w : PTm 1) :=
  FirstCover.Matches M x C.test (var 0) v w

def pairs (C : ClassList) : PTm 3 :=
  inst3 C.test (inst2 C.rows (var 0) (var 2)) (inst2 C.rows (var 1) (var 2)) (var 2)

def size (C : ClassList) := FirstCover.length C.pairs C.count (var 0)

def rep (C : ClassList) : PTm 2 :=
  inst2 C.rows (FirstCover.entry C.pairs (inst1 C.count (var 1)) (var 1) (var 0)) (var 1)

def compareRow (C : ClassList) : PTm 3 :=
  inst3 C.test (inst2 C.rep (var 1) (var 2)) (var 0) (var 2)

def label (C : ClassList) : PTm 2 :=
  inst3 (FirstPreimage.inverse C.compareRow C.size) (var 0) zero (var 1)

theorem pairs_at (C : ClassList) (i j : PTm 1) :
    inst3 C.pairs i j (var 0) = inst3 C.test (read C.rows i) (read C.rows j) (var 0) := by
  change Syn.subst ![i,j,var 0] C.pairs = _
  simp only [pairs,read,subst_inst3,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem rep_at (C : ClassList) (i : PTm 1) :
    read C.rep i = read C.rows (FirstCover.entry C.pairs C.count (var 0) i) := by
  change Syn.subst ![i,var 0] C.rep = _
  simp only [rep,read,subst_inst2,FirstCover.subst_entry,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem compareRow_at (C : ClassList) (v i : PTm 1) :
    inst3 C.compareRow v i (var 0) = inst3 C.test (read C.rep i) v (var 0) := by
  change Syn.subst ![v,i,var 0] C.compareRow = _
  simp only [compareRow,read,subst_inst3,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem label_at (C : ClassList) (v : PTm 1) :
    read C.label v = inst3 (FirstPreimage.inverse C.compareRow C.size) v zero (var 0) := by
  change Syn.subst ![v,var 0] C.label = _
  simp only [label,subst_inst3,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

#print axioms pairs_at
#print axioms rep_at
#print axioms compareRow_at
#print axioms label_at

end ClassList

end LeanProofs.IPRA.Foundations.GeneratedModels
