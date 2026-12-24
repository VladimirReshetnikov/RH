import IPRADerivations.Foundations.GeneratedModels.BoxPaddingSum
import IPRADerivations.Core.SumTactics

/-! # A row with a single exponent at column zero -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

def singleBox : PTm 3 := eqb (var 1) zero

theorem singleBox_at {n : ℕ} (i j z : PTm n) : inst3 singleBox i j z = eqb j zero := by
  simp only [inst3,singleBox,subst_eqb,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,PTm.subst_zero]

theorem firstWeight_single {M : PRAModel} {x : M.V} {q : PTm 1}
    (pos : le one q ∈ theory M x) :
    (firstWeight singleBox q (var 0) ≐ one) ∈ theory M x := by
  have row := sum_eq_model (M := M) (x := x) (rowB singleBox) (dB (one : PTm 2))
    q (pairT zero (var 0)) (pairT zero (var 0)) (by
      intro j _
      rw [inst2_dB,SumTactics.inst2_one]
      ipra_derive []
      refine (Fubini.row_pt singleBox zero j (var 0)).eqTrans ?_
      rw [singleBox_at]
      exact ipra_chain [eqb_comm j zero,
        Common.congrEqb (fst_pair zero (var 0)).eqSymm (.eqRefl j),Common.mul_one_right' _])
  ipra_derive [row,pos]
  have d := sum_delta (one : PTm 2) (c := zero) (N := q) (x := var 0) pos
  rw [SumTactics.inst2_one] at d
  exact ipra_chain [oB_at singleBox zero q (var 0),row,d]

#print axioms singleBox_at
#print axioms firstWeight_single

end LeanProofs.IPRA.Foundations.GeneratedModels
