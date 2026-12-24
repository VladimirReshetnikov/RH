import IPRADerivations.Foundations.GeneratedModels.BoxPadding
import IPRADerivations.Foundations.GeneratedModels.BoxSumRows
import IPRADerivations.Foundations.GeneratedModels.BoxSumLinearity
import IPRADerivations.Core.SumOrder

/-! # Weight of a table with a zero prefix and repeated first row -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.RectangularSums (boxSum)

def firstWeight {n : ℕ} (A : PTm 3) (q z : PTm n) := inst2 (oB A) zero (pairT q z)

ipra_subst firstWeight [subst_inst2,subst_pairT]

theorem box_sum_pad {M : PRAModel} {x : M.V} (A : PTm 3) (k r q : PTm 1) :
    (boxSum (padBox A k) (k+r) q (var 0) ≐ r * firstWeight A q (var 0)) ∈ theory M x := by
  have start : (boxSum (padBox A k) k q (var 0) ≐ zero * boxSum A k q (var 0)) ∈
      theory M x := by
    apply box_sum_scale
    intro i j hi _
    ipra_derive [e := padBox_before A j hi]
    exact e.eqTrans (zero_mul _).eqSymm
  have cut := sum_suffix_model (M := M) (x := x) (oB (padBox A k)) (var 1)
    k r (pairT q (var 0)) (firstWeight A q (var 0)) (by
      intro i _
      have row := box_row_eq (M := M) (x := x) (q := q) (fun j _ =>
        padBox_tail A k i j)
      exact ipra_fact [row] => row.eqSymm)
  ipra_derive [start,cut]
  exact ipra_chain [cut,congrAdd (start.eqTrans (zero_mul _)) (sum_const_param r _),zero_add _]

#print axioms subst_firstWeight
#print axioms box_sum_pad

end LeanProofs.IPRA.Foundations.GeneratedModels
