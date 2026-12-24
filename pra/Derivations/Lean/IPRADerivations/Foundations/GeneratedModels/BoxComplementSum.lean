import IPRADerivations.Foundations.GeneratedModels.BoxComplement
import IPRADerivations.Foundations.GeneratedModels.BoxFullWeight

/-! # The total of a complementary table and bounds on its entries -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V} {A B D : PTm 3} {n q m i j : PTm 1}

theorem box_cell_le (A : PTm 3) (y : PTm 1) (hi : lt i n ∈ theory M x)
    (hj : lt j q ∈ theory M x) :
    le (inst3 A i j y) (boxSum A n q y) ∈ theory M x := by
  ipra_derive [hi,hj]
  exact le_trans (le_congr (Fubini.row_pt A i j y) (oB_at A i q y).eqSymm
    (term_le_sum (rowB A) hj)) (term_le_sum (oB A) hi)

theorem BoxComplement.total (h : BoxComplement M x n q m A B D)
    (same : (boxSum A n q (var 0) ≐ boxSum B n q (var 0)) ∈ theory M x) :
    (boxSum D n q (var 0) ≐ m * (n * q)) ∈ theory M x := by
  have sum := box_sum_add (M := M) (x := x) (k := n) (q := q) (C := A + D) (A := A) (B := D)
    (w := var 0) (y := var 0) (z := var 0) (by
      intro i j _ _
      rw [inst3_add]
      exact of_derivation .nil (.eqRefl _))
  have fill := box_sum_add (M := M) (x := x) (k := n) (q := q) (C := A + D)
    (A := scaleBox m one) (B := B) (w := var 0) (y := var 0) (z := var 0) (by
      intro i j hi hj
      rw [← inst3_add]
      exact h i j hi hj)
  ipra_derive [sum,fill,same,scale := box_sum_scaleBox (M := M) (x := x) m one n q,
    full := box_sum_full (M := M) (x := x) n q]
  apply add_left_cancel (a := boxSum A n q (var 0))
  exact ipra_chain [← sum,fill,congrAdd (scale.eqTrans (congrMul (.eqRefl _) full)) same.eqSymm,
    add_comm _ _]

#print axioms box_cell_le
#print axioms BoxComplement.total

end LeanProofs.IPRA.Foundations.GeneratedModels
