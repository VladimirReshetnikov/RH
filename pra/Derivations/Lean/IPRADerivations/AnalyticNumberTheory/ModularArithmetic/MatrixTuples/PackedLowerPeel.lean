import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCyclicChart
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMapSteps

/-! # Recovering the last coefficient of a split list

A left inverse that vanishes on earlier generators reads the final
scalar matrix. Its first row gives the actual last coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d t j w z B L i a b : PTm n}
variable {U S : PTm 2}

theorem lower_step (U S : PTm 2) (p d t j i w z : PTm n) :
    Γ ⊢[PRAAx] lower U S p zero d t (succ j) i w z ≐
      add p t d (lower U S p zero d t j i w z)
        (mul p t d d (inst2 U j w) (inst2 S (column p d i j) z)) := by
  refine (lower_succ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [zero_add] using [subst_add,subst_mul,subst_inst2,subst_column]

theorem last_scalar (i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (h : Γ ⊢[PRAAx] splitsNext U p d t j w L) :
    Γ ⊢[PRAAx] mul p d t d L (lower U S p zero d t (succ j) i w z) ≐ inst2 S (column p d i j) z := by
  have a := le_trans Common.one_le_two hp
  have b := (rowChart_at hc (column_lt _ i j a)).andE₁
  refine (mul_eq _ _ _ _ (.eqRefl _) (lower_step _ _ _ _ _ _ _ _ _)).eqTrans
    ((mul_add _ _ _ _ _ _ a).eqTrans ?_)
  refine (add_eq _ _ _ (kills_lower _ _ _ _ a h.andE₁)
    ((mul_assoc _ _ _ _ _ _ _ a).eqSymm.eqTrans
      ((mul_eq _ _ _ _ h.andE₂ (.eqRefl _)).eqTrans (unit_mul hp b)))).eqTrans ?_
  exact (add_comm _ _ _ _ a).eqTrans (add_zero a b)

theorem peel_lower (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (h : Γ ⊢[PRAAx] splitsNext U p d t j w L)
    (e : Γ ⊢[PRAAx] lower U S p zero d t (succ j) a w z ≐ lower U S p zero d t (succ j) b w z) :
    Γ ⊢[PRAAx] (column p d a j ≐ column p d b j) ⋏
      lower U S p zero d t j a w z ≐ lower U S p zero d t j b w z := by
  have pos := le_trans Common.one_le_two hp
  have eq := (last_scalar a hp hc h).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (.eqRefl L) e).eqTrans (last_scalar b hp hc h))
  refine .andI ?_ (add_cancel (C := mul p t d d (inst2 U j w) (inst2 S (column p d b j) z))
    pos (lower_lt _ _ _ _ _ _ _ _ _ pos) (lower_lt _ _ _ _ _ _ _ _ _ pos) ?_)
  · exact (rowChart_at hc (column_lt _ _ _ pos)).andE₂.andE₂.eqSymm.eqTrans
      ((row_eq _ _ _ _ eq).eqTrans (rowChart_at hc (column_lt _ _ _ pos)).andE₂.andE₂)
  exact (add_eq _ _ _ (.eqRefl _) (mul_eq _ _ _ _ (.eqRefl _) eq.eqSymm)).eqTrans
    ((lower_step _ _ _ _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (lower_step _ _ _ _ _ _ _ _ _)))

#print axioms peel_lower

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
