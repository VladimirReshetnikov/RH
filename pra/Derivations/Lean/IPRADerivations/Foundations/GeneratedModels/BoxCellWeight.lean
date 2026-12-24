import IPRADerivations.Foundations.GeneratedModels.BoxSumRows
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.SumTactics

/-! # Rectangular tables supported at a single cell -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V}

/-- A sum supported at a named index has the weight at that index. -/
theorem sum_point_model (F : PTm 2) (y : PTm 1) {i n K : PTm 1}
    (hi : lt i n ∈ theory M x)
    (h : ∀ a, lt a n ∈ theory M x → (inst2 F a y ≐ eqb i a * K) ∈ theory M x) :
    (ap2 (sumF F) n y ≐ K) ∈ theory M x := by
  have s := sum_eq_model (M := M) (x := x) F (dB (var 1)) n y (pairT i K) (by
    intro a ha
    rw [inst2_dB,SumTactics.inst2_var1]
    ipra_derive [e := h a ha]
    exact e.eqTrans (congrMul (Common.congrEqb (fst_pair i K) (.eqRefl a)) (snd_pair i K)).eqSymm)
  ipra_derive [s,hi]
  exact s.eqTrans (sum_delta (var 1) (x := K) hi)

def cellBox (i j : PTm 1) : PTm 3 :=
  eqb (inst1 i (var 2)) (var 0) * eqb (inst1 j (var 2)) (var 1)

theorem cellBox_at (i j a b : PTm 1) :
    inst3 (cellBox i j) a b (var 0) = eqb i a * eqb j b := by
  simp only [cellBox,inst3,PTm.subst_mul,subst_eqb,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons,inst1_var]

theorem box_sum_cell {i j n q : PTm 1}
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    (boxSum (cellBox i j) n q (var 0) ≐ one) ∈ theory M x := by
  refine sum_point_model (oB (cellBox i j)) (pairT q (var 0)) hi ?_
  intro a _
  have row := sum_point_model (rowB (cellBox i j)) (pairT a (var 0)) (K := eqb i a) hj (by
    intro b _
    ipra_derive []
    refine (Fubini.row_pt (cellBox i j) a b (var 0)).eqTrans ?_
    rw [cellBox_at]
    exact mul_comm _ _)
  ipra_derive [row]
  exact ipra_chain [oB_at (cellBox i j) a q (var 0),row,Common.mul_one_right' _]

#print axioms sum_point_model
#print axioms cellBox_at
#print axioms box_sum_cell

end LeanProofs.IPRA.Foundations.GeneratedModels
