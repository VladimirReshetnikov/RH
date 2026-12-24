import IPRADerivations.Foundations.GeneratedModels.BoxPrefix
import IPRADerivations.Foundations.GeneratedModels.BoxCellIndex
import IPRADerivations.Foundations.GeneratedModels.BoxComplement

/-! # Appending a cell to the prefix of a rectangular table -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {n q k i j : PTm 1}

def flatEntry (A : PTm 3) (q k : PTm 1) := inst3 A (quo k q) (rem k q) (var 0)

theorem cutBox_step (A : PTm 3) (k i : PTm 1) (hj : lt j q ∈ theory M x) :
    (inst3 (cutBox A q (succ k)) i j (var 0) ≐
      inst3 (cutBox A q k + scaleBox (flatEntry A q k) (cellBox (quo k q) (rem k q)))
        i j (var 0)) ∈ theory M x := by
  rw [inst3_add,scaleBox_at]
  have cell := cellBox_flat (i := i) k q hj
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le k (i*q+j))) with after | before
  · ipra_derive [cell,after,old := cutBox_out A (ipra_fact [after] => le_of_lt after),
      new := cutBox_out A (k := succ k) after]
    exact ipra_chain [new,← old,← add_zero _,
      congrAdd (.eqRefl _) (mul_eq_zero_of_right (cell.eqTrans (eqb_zero_of_lt after))).eqSymm]
  have new := cutBox_in A (ipra_fact [before] => Order.lt_succ_of_le before)
  rcases mem_or_iff.mp (ipra_fact [before] => lt_or_eq_of_le before) with earlier | hit
  · ipra_derive [cell,earlier,new,old := cutBox_in A earlier]
    exact ipra_chain [new,← old,← add_zero _,
      congrAdd (.eqRefl _) (mul_eq_zero_of_right (cell.eqTrans (eqb_zero_of_gt earlier))).eqSymm]
  have old := cutBox_out A (ipra_fact [hit] => le_congr hit (.eqRefl _) (le_refl _))
  unfold flatEntry
  ipra_derive [cell,hit,new,old,e := flat_hit A hj hit]
  exact ipra_chain [new,← e,← Common.mul_one_right _,← zero_add _,
    ← congrAdd old (congrMul (.eqRefl _) (cell.eqTrans (eqb_of_eq hit.eqSymm)))]

#print axioms cutBox_step

end LeanProofs.IPRA.Foundations.GeneratedModels
