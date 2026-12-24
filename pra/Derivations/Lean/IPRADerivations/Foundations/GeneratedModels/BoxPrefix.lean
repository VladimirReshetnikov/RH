import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Descent
import IPRADerivations.Core.MultiSums
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # Keeping a prefix of a rectangular array in row-major order -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V}

def cutBox (A : PTm 3) (q k : PTm 1) : PTm 3 :=
  eqb (monus (succ (var 0 * inst1 q (var 2) + var 1)) (inst1 k (var 2))) zero * A

theorem cutBox_at (A : PTm 3) (q k i j : PTm 1) :
    inst3 (cutBox A q k) i j (var 0) = eqb (monus (succ (i*q+j)) k) zero * inst3 A i j (var 0) := by
  simp only [inst3,cutBox,PTm.subst_mul,subst_eqb,PTm.subst_monus,PTm.subst_succ,PTm.subst_add,
    subst_inst1,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var]

theorem cutBox_in (A : PTm 3) {q k i j : PTm 1} (h : lt (i*q+j) k ∈ theory M x) :
    (inst3 (cutBox A q k) i j (var 0) ≐ inst3 A i j (var 0)) ∈ theory M x := by
  rw [cutBox_at]
  ipra_derive [h]
  have on := eqb_of_eq (a := monus (succ (i*q+j)) k) (b := zero) h
  exact (congrMul on (.eqRefl _)).eqTrans (one_mul _)

theorem cutBox_out (A : PTm 3) {q k i j : PTm 1} (h : le k (i*q+j) ∈ theory M x) :
    (inst3 (cutBox A q k) i j (var 0) ≐ zero) ∈ theory M x := by
  rw [cutBox_at]
  ipra_derive [h]
  have off := eqb_zero_of_gt (b := zero)
    (Common.one_le_monus_of_lt k (succ (i*q+j)) (Order.lt_succ_of_le h))
  exact (congrMul off (.eqRefl _)).eqTrans (zero_mul _)

theorem cutBox_full (A : PTm 3) {n q i j : PTm 1}
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    (inst3 (cutBox A q (n*q)) i j (var 0) ≐ inst3 A i j (var 0)) ∈ theory M x :=
  by
  apply cutBox_in
  ipra_derive [hi,hj]
  exact FiniteSetExponential.pair_lt hi hj

#print axioms cutBox_at
#print axioms cutBox_in
#print axioms cutBox_out
#print axioms cutBox_full

end LeanProofs.IPRA.Foundations.GeneratedModels
