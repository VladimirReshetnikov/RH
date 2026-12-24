import IPRADerivations.Core.RectangularSums
import IPRADerivations.Core.Chain
import IPRADerivations.Foundations.GeneratedModels.SumRotation
import IPRADerivations.Foundations.GeneratedModels.SumEquality

/-! # Reading and rotating the rows in a rectangular sum -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V} {A B C : PTm 3} {i j k q y z w K : PTm 1}

theorem box_row_eq {r : PTm 1}
    (h : ∀ j, lt j q ∈ theory M x → (inst3 A i j y ≐ inst3 B r j z) ∈ theory M x) :
    (inst2 (oB A) i (pairT q y) ≐ inst2 (oB B) r (pairT q z)) ∈ theory M x := by
  have rows := sum_eq_model (M := M) (x := x) (rowB A) (rowB B) q (pairT i y) (pairT r z) (by
    intro j hj
    ipra_derive [e := h j hj]
    exact ipra_chain [Fubini.row_pt A i j y,e,← Fubini.row_pt B r j z])
  ipra_derive [rows]
  exact ipra_chain [oB_at A i q y,rows,← oB_at B r q z]

theorem box_sum_eq
    (h : ∀ i j, lt i k ∈ theory M x → lt j q ∈ theory M x →
      (inst3 A i j y ≐ inst3 B i j z) ∈ theory M x) :
    (boxSum A k q y ≐ boxSum B k q z) ∈ theory M x :=
  sum_eq_model _ _ _ _ _ fun i hi => box_row_eq fun j hj => h i j hi hj

theorem box_sum_rotate
    (row : ∀ i j, lt i k ∈ theory M x → lt j q ∈ theory M x →
      (inst3 B i j z ≐ inst3 A (succ i) j y) ∈ theory M x)
    (last : ∀ j, lt j q ∈ theory M x → (inst3 B k j z ≐ inst3 A zero j y) ∈ theory M x) :
    (boxSum A (succ k) q y ≐ boxSum B (succ k) q z) ∈ theory M x :=
  sum_rotate_model (oB A) (oB B) k (pairT q y) (pairT q z)
    (fun i hi => box_row_eq fun j hj => row i j hi hj) (box_row_eq last)

#print axioms box_row_eq
#print axioms box_sum_eq
#print axioms box_sum_rotate

end LeanProofs.IPRA.Foundations.GeneratedModels
