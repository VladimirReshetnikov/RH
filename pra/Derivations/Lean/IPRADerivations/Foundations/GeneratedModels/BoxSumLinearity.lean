import IPRADerivations.Core.RectangularSums
import IPRADerivations.Core.Chain
import IPRADerivations.Foundations.GeneratedModels.SumLinearity

/-! # Adding and scaling the entries of a rectangular sum -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V} {A B C : PTm 3} {i j k q y z w K : PTm 1}

theorem box_sum_add
    (h : ∀ i j, lt i k ∈ theory M x → lt j q ∈ theory M x →
      (inst3 C i j w ≐ inst3 A i j y + inst3 B i j z) ∈ theory M x) :
    (boxSum C k q w ≐ boxSum A k q y + boxSum B k q z) ∈ theory M x := by
  apply sum_add_model (oB A) (oB B) (oB C) k (pairT q y) (pairT q z) (pairT q w)
  intro i hi
  have r := sum_add_model (M := M) (x := x) (rowB A) (rowB B) (rowB C)
    q (pairT i y) (pairT i z) (pairT i w) (by
      intro j hj
      ipra_derive [e := h i j hi hj]
      exact ipra_chain [Fubini.row_pt C i j w,e,
        ← congrAdd (Fubini.row_pt A i j y) (Fubini.row_pt B i j z)])
  ipra_derive [r]
  exact ipra_chain [oB_at C i q w,r,← congrAdd (oB_at A i q y) (oB_at B i q z)]

theorem box_sum_scale
    (h : ∀ i j, lt i k ∈ theory M x → lt j q ∈ theory M x →
      (inst3 C i j w ≐ K * inst3 A i j y) ∈ theory M x) :
    (boxSum C k q w ≐ K * boxSum A k q y) ∈ theory M x := by
  apply sum_scale_model (oB C) (oB A) k (pairT q w) (pairT q y) K
  intro i hi
  have r := sum_scale_model (M := M) (x := x) (rowB C) (rowB A)
    q (pairT i w) (pairT i y) K (by
      intro j hj
      ipra_derive [e := h i j hi hj]
      exact ipra_chain [Fubini.row_pt C i j w,e,← congrMul (.eqRefl K) (Fubini.row_pt A i j y)])
  ipra_derive [r]
  exact ipra_chain [oB_at C i q w,r,← congrMul (.eqRefl K) (oB_at A i q y)]

#print axioms box_sum_add
#print axioms box_sum_scale

end LeanProofs.IPRA.Foundations.GeneratedModels
