import IPRADerivations.Core.RectangularSums
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.GeneratedModels.SumEquality

/-! # Weight of a rectangle filled with ones -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.RectangularSums (boxSum)

theorem box_sum_full {M : PRAModel} {x : M.V} (n q : PTm 1) :
    (boxSum one n q (var 0) ≐ n * q) ∈ theory M x := by
  have rows := sum_eq_model (M := M) (x := x) (oB one) (var 1) n (pairT q (var 0)) q (by
    intro i _
    ipra_derive []
    refine (oB_at one i q (var 0)).eqTrans ?_
    simp only [rowB,one,PTm.subst_succ,PTm.subst_zero]
    exact sum_one_body q (pairT i (var 0)))
  ipra_derive [rows]
  exact rows.eqTrans (sum_const_param n q)

#print axioms box_sum_full

end LeanProofs.IPRA.Foundations.GeneratedModels
