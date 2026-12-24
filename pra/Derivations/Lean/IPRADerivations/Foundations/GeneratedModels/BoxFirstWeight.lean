import IPRADerivations.Foundations.GeneratedModels.BoxPaddingSum

/-! # Comparing two arrays by their first rows

If the difference in each column is constant, repeating the opposite
first row on each side makes the entries agree. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V}

theorem box_sum_repeat (A : PTm 3) (n q : PTm 1) :
    (boxSum (padBox A zero) n q (var 0) ≐ n * firstWeight A q (var 0)) ∈ theory M x := by
  ipra_derive [h := box_sum_pad (M := M) (x := x) A zero n q]
  exact (congrAp2 (sumF (oB (padBox A zero))) (zero_add n).eqSymm (.eqRefl _)).eqTrans h

private theorem read_add (A B : PTm 3) (i j : PTm 1) :
    inst3 (A+B) i j (var 0) = inst3 A i j (var 0) + inst3 B i j (var 0) := by
  simp only [inst3,PTm.subst_add]

theorem box_difference_at {A B : PTm 3} {i j : PTm 1}
    (h : (inst3 A i j (var 0) + inst3 B zero j (var 0) ≐
      inst3 B i j (var 0) + inst3 A zero j (var 0)) ∈ theory M x) :
    (inst3 (A + padBox B zero) i j (var 0) ≐ inst3 (B + padBox A zero) i j (var 0)) ∈
      theory M x := by
  rw [read_add,read_add]
  have start : le zero i ∈ theory M x := of_derivation .nil (zero_le i)
  ipra_derive [h,a := padBox_after A j start,b := padBox_after B j start]
  exact ipra_chain [congrAdd (.eqRefl _) b,h,congrAdd (.eqRefl _) a.eqSymm]

private theorem sum_plus_repeat (A B : PTm 3) (n q : PTm 1) :
    (boxSum (A + padBox B zero) n q (var 0) ≐
      boxSum A n q (var 0) + n * firstWeight B q (var 0)) ∈ theory M x := by
  have split : (boxSum (A + padBox B zero) n q (var 0) ≐
      boxSum A n q (var 0) + boxSum (padBox B zero) n q (var 0)) ∈ theory M x := by
    apply box_sum_add
    intro i j _ _
    rw [read_add]
    exact of_derivation .nil (.eqRefl _)
  ipra_derive [split,r := box_sum_repeat (M := M) (x := x) B n q]
  exact split.eqTrans (congrAdd (.eqRefl _) r)

theorem box_sum_difference {A B : PTm 3} {n q : PTm 1}
    (h : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
      (inst3 A i j (var 0) + inst3 B zero j (var 0) ≐
        inst3 B i j (var 0) + inst3 A zero j (var 0)) ∈ theory M x) :
    (boxSum A n q (var 0) + n * firstWeight B q (var 0) ≐
      boxSum B n q (var 0) + n * firstWeight A q (var 0)) ∈ theory M x := by
  have eq := box_sum_eq (M := M) (x := x) (k := n) (q := q)
    (fun i j hi hj => box_difference_at (h i j hi hj))
  ipra_derive [eq,left := sum_plus_repeat (M := M) (x := x) A B n q,
    right := sum_plus_repeat (M := M) (x := x) B A n q]
  exact ipra_chain [← left,eq,right]

#print axioms box_sum_repeat
#print axioms box_difference_at
#print axioms box_sum_difference

end LeanProofs.IPRA.Foundations.GeneratedModels
