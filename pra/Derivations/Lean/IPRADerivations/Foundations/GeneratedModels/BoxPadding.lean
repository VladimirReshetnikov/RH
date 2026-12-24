import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Descent
import IPRADerivations.Core.MultiSums
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # Repeating the first row of an array after a prefix of zero rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V}

def padBox (A : PTm 3) (k : PTm 1) : PTm 3 :=
  eqb (monus (inst1 k (var 2)) (var 0)) zero * inst3 A zero (var 1) (var 2)

private theorem padBox_read (A : PTm 3) (k i j : PTm 1) :
    inst3 (padBox A k) i j (var 0) = eqb (monus k i) zero * inst3 A zero j (var 0) := by
  change Syn.subst ![i,j,var 0] (padBox A k) = _
  simp only [padBox,PTm.subst_mul,subst_eqb,PTm.subst_monus,subst_inst1,subst_inst3,
    PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,inst1_var]

theorem padBox_before (A : PTm 3) {i k : PTm 1} (j : PTm 1) (hi : lt i k ∈ theory M x) :
    (inst3 (padBox A k) i j (var 0) ≐ zero) ∈ theory M x := by
  rw [padBox_read]
  ipra_derive [hi]
  have off := eqb_zero_of_gt (b := zero) (Common.one_le_monus_of_lt i k hi)
  exact (congrMul off (.eqRefl _)).eqTrans (zero_mul _)

theorem padBox_after (A : PTm 3) {i k : PTm 1} (j : PTm 1) (hi : le k i ∈ theory M x) :
    (inst3 (padBox A k) i j (var 0) ≐ inst3 A zero j (var 0)) ∈ theory M x := by
  rw [padBox_read]
  ipra_derive [hi]
  exact (congrMul (eqb_of_eq (a := monus k i) (b := zero) hi) (.eqRefl _)).eqTrans (one_mul _)

theorem padBox_tail (A : PTm 3) (k i j : PTm 1) :
    (inst3 (padBox A k) (k+i) j (var 0) ≐ inst3 A zero j (var 0)) ∈ theory M x :=
  padBox_after A j (of_derivation .nil (le_add_right k i))

#print axioms padBox_before
#print axioms padBox_after
#print axioms padBox_tail

end LeanProofs.IPRA.Foundations.GeneratedModels
