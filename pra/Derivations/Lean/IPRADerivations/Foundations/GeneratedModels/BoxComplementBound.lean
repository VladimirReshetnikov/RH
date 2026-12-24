import IPRADerivations.Foundations.GeneratedModels.BoxComplementSum
import IPRADerivations.Foundations.GeneratedModels.BoxMaximum

/-! # A complementary table vanishing at a largest difference -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V} {A B D : PTm 3} {n q m i j : PTm 1}

theorem BoxComplement.zero_at (h : BoxComplement M x n q m A B D)
    (same : (boxSum A n q (var 0) ≐ boxSum B n q (var 0)) ∈ theory M x)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (hit : (monus (inst3 A i j (var 0)) (inst3 B i j (var 0)) ≐ m) ∈ theory M x) :
    (inst3 D i j (var 0) ≐ zero) ∈ theory M x := by
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil
    (le_total (inst3 A i j (var 0)) (inst3 B i j (var 0)))) with small | big
  · ipra_derive [hi,hj,hit,small,total := h.total same]
    exact RectangularSums.box_at D n q (var 0) i j
      (total.eqTrans (mul_eq_zero_of_left (hit.eqSymm.eqTrans small))) hi hj
  ipra_derive [big,hit,cell := h.cell hi hj]
  have e := (eq_add_of_le big).eqTrans ((congrAdd (.eqRefl _) hit).eqTrans (add_comm _ _))
  exact add_left_cancel (cell.eqTrans (e.eqSymm.eqTrans (add_zero _).eqSymm))

theorem BoxComplement.reverse_le (h : BoxComplement M x n q m A B D)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    le (monus (inst3 B i j (var 0)) (inst3 A i j (var 0))) (boxSum D n q (var 0)) ∈ theory M x := by
  ipra_derive [e := h.cell hi hj,d := box_cell_le D (var 0) hi hj]
  exact le_trans (Order.monus_le_of_le_add
    (le_congr (.eqRefl _) e.eqSymm (le_add_left _ _))) d

/-- A single missing cell and a bound for both differences, even when all
positive differences vanish. -/
theorem box_complement (hn : le one n ∈ theory M x) (hq : le one q ∈ theory M x)
    (same : (boxSum A n q (var 0) ≐ boxSum B n q (var 0)) ∈ theory M x) :
    ∃ i j m D, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧ BoxComplement M x n q m A B D ∧
      (inst3 D i j (var 0) ≐ zero) ∈ theory M x ∧ le m (boxSum D n q (var 0)) ∈ theory M x ∧
      ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x →
        le (monus (inst3 A k l (var 0)) (inst3 B k l (var 0))) (boxSum D n q (var 0)) ∈ theory M x ∧
        le (monus (inst3 B k l (var 0)) (inst3 A k l (var 0))) (boxSum D n q (var 0)) ∈ theory M x := by
  obtain ⟨i,j,hi,hj,maximal⟩ := box_maximum (monus A B) (var 0) hn hq
  simp only [inst3_monus] at maximal
  let m := monus (inst3 A i j (var 0)) (inst3 B i j (var 0))
  have h := box_complement_of_le maximal
  have mn : le m (boxSum (complementBox A B m) n q (var 0)) ∈ theory M x := by
    ipra_derive [hn,hq,e := h.total same]
    exact le_congr (Common.mul_one_right _) e.eqSymm (mul_le_mul_left m (Common.one_le_mul n q hn hq))
  refine ⟨i,j,m,_,hi,hj,h,h.zero_at same hi hj (of_derivation .nil (.eqRefl _)),mn,?_⟩
  intro k l hk hl
  exact ⟨ipra_fact [top := maximal k l hk hl,mn] => le_trans top mn,h.reverse_le hk hl⟩

#print axioms BoxComplement.zero_at
#print axioms BoxComplement.reverse_le
#print axioms box_complement

end LeanProofs.IPRA.Foundations.GeneratedModels
