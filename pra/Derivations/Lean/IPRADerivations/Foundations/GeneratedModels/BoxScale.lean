import IPRADerivations.Core.Descent
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Foundations.GeneratedModels.BoxSumLinearity

/-! # Scaling rectangular arrays and detecting strict gaps -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V}

def scaleBox (c : PTm 1) (A : PTm 3) : PTm 3 := inst1 c (var 2) * A

theorem scaleBox_at (c : PTm 1) (A : PTm 3) (i j : PTm 1) :
    inst3 (scaleBox c A) i j (var 0) = c * inst3 A i j (var 0) := by
  simp only [inst3,scaleBox,PTm.subst_mul,subst_inst1,Syn.subst_var,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var]

theorem box_sum_scaleBox (c : PTm 1) (A : PTm 3) (n q : PTm 1) :
    (boxSum (scaleBox c A) n q (var 0) ≐ c * boxSum A n q (var 0)) ∈ theory M x := by
  apply box_sum_scale
  intro i j _ _
  rw [scaleBox_at]
  exact of_derivation .nil (.eqRefl _)

theorem le_of_scaled_gap {a b H : PTm 1}
    (h : le (monus (succ H * a) (succ H * b)) H ∈ theory M x) :
    le a b ∈ theory M x := by
  ipra_derive [h]
  have small := lt_congr (Common.monus_scale a b (succ H)) (Common.mul_one_right' (succ H))
    (Order.lt_succ_of_le h)
  exact le_antisymm (Order.le_of_lt_succ (Order.lt_of_mul_lt_mul_left small)) (zero_le _)

#print axioms scaleBox_at
#print axioms box_sum_scaleBox
#print axioms le_of_scaled_gap

end LeanProofs.IPRA.Foundations.GeneratedModels
