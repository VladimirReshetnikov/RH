import IPRADerivations.Core.Descent
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Foundations.GeneratedModels.BoxSumRows

/-! # Cycling the first row of a rectangular array to the end -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V}

def rotateBox (A : PTm 3) (k : PTm 1) : PTm 3 :=
  inst3 A (sel (eqb (var 0) (inst1 k (var 2))) zero (succ (var 0))) (var 1) (var 2)

private theorem rotateBox_read (A : PTm 3) (k i j : PTm 1) :
    inst3 (rotateBox A k) i j (var 0) = inst3 A (sel (eqb i k) zero (succ i)) j (var 0) := by
  change Syn.subst ![i,j,var 0] (rotateBox A k) = _
  simp only [rotateBox,subst_inst3,sel,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,
    subst_eqb,subst_inst1,one,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons,inst1_var]

theorem rotateBox_at (A : PTm 3) {i k : PTm 1} (j : PTm 1) (hi : lt i k ∈ theory M x) :
    (inst3 (rotateBox A k) i j (var 0) ≐ inst3 A (succ i) j (var 0)) ∈ theory M x := by
  rw [rotateBox_read]
  ipra_derive [hi]
  exact congrInst3 A (sel_zero (eqb_zero_of_lt hi)) (.eqRefl j) (.eqRefl _)

theorem rotateBox_last (A : PTm 3) (k j : PTm 1) :
    (inst3 (rotateBox A k) k j (var 0) ≐ inst3 A zero j (var 0)) ∈ theory M x := by
  rw [rotateBox_read]
  ipra_derive []
  exact congrInst3 A (sel_one (eqb_of_eq (.eqRefl k))) (.eqRefl j) (.eqRefl _)

theorem box_sum_rotateBox (A : PTm 3) (k q : PTm 1) :
    (boxSum A (succ k) q (var 0) ≐ boxSum (rotateBox A k) (succ k) q (var 0)) ∈ theory M x :=
  box_sum_rotate (fun _ j hi _ => rotateBox_at A j hi) (fun j _ => rotateBox_last A k j)

#print axioms rotateBox_at
#print axioms rotateBox_last
#print axioms box_sum_rotateBox

end LeanProofs.IPRA.Foundations.GeneratedModels
