import IPRADerivations.Foundations.GeneratedModels.BoxScale
import IPRADerivations.Foundations.GeneratedModels.BoxMonus

/-! # Fill a rectangle to a constant excess over a second rectangle -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {A B D : PTm 3} {n q m i j : PTm 1}

theorem inst3_add (A B : PTm 3) (i j y : PTm 1) :
    inst3 (A + B) i j y = inst3 A i j y + inst3 B i j y := by
  simp only [inst3,PTm.subst_add]

/-- Fill the first table up to the second table plus a constant. -/
def complementBox (A B : PTm 3) (m : PTm 1) := monus (scaleBox m one + B) A

def BoxComplement (M : PRAModel) (x : M.V) (n q m : PTm 1) (A B D : PTm 3) : Prop :=
  ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
    (inst3 (A + D) i j (var 0) ≐ inst3 (scaleBox m one + B) i j (var 0)) ∈ theory M x

theorem scaled_one_at (m i j : PTm 1) :
    (inst3 (scaleBox m one) i j (var 0) ≐ m) ∈ theory M x := by
  rw [scaleBox_at]
  simp only [inst3,one,PTm.subst_succ,PTm.subst_zero]
  exact of_derivation .nil (Common.mul_one_right m)

theorem box_complement_of_le
    (bound : ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x →
      le (monus (inst3 A k l (var 0)) (inst3 B k l (var 0))) m ∈ theory M x) :
    BoxComplement M x n q m A B (complementBox A B m) := by
  intro k l hk hl
  rw [inst3_add,complementBox,inst3_monus,inst3_add]
  ipra_derive [b := bound k l hk hl,e := scaled_one_at (M := M) (x := x) m k l]
  refine (eq_add_of_le ?_).eqSymm
  exact le_trans (Common.le_add_monus _ _)
    (le_congr (.eqRefl _) (add_comm _ _) (add_le_add_left _ (le_congr (.eqRefl _) e.eqSymm b)))

theorem BoxComplement.cell (h : BoxComplement M x n q m A B D)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    (inst3 A i j (var 0) + inst3 D i j (var 0) ≐ m + inst3 B i j (var 0)) ∈ theory M x := by
  have f := h i j hi hj
  rw [inst3_add,inst3_add] at f
  ipra_derive [f,e := scaled_one_at (M := M) (x := x) m i j]
  exact f.eqTrans (congrAdd e (.eqRefl _))

#print axioms inst3_add
#print axioms scaled_one_at
#print axioms box_complement_of_le
#print axioms BoxComplement.cell

end LeanProofs.IPRA.Foundations.GeneratedModels
