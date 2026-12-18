import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedVerticalOps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRows

/-! # Extracting rows from vertically concatenated rectangles -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t d i : PTm n}

theorem row_vertical_top (d F V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] row p N d (vertical p m t d F V) i ≐ row p m d F i := by
  refine ext hp (column_size _ _ _ hp) (column_size _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hz,hj] with [hp,hn,hi] using [subst_entry,subst_row,subst_vertical]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  exact (row_at _ hp (top_index hn hi) hj).eqTrans ((vertical_top _ _ hp hn hi hj).eqTrans
    (row_at _ hp hi hj).eqSymm)

theorem row_vertical_bottom (d F V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] row p N d (vertical p m t d F V) (m+i) ≐ row p t d V i := by
  refine ext hp (column_size _ _ _ hp) (column_size _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hz,hj] with [hp,hn,hi] using [subst_entry,subst_row,subst_vertical]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  exact (row_at _ hp (bottom_index hn hi) hj).eqTrans ((vertical_bottom _ _ hp hn hi hj).eqTrans
    (row_at _ hp hi hj).eqSymm)

theorem row_vertical_succ (d F V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (hi : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] row p N d (vertical p one t d F V) (succ i) ≐ row p t d V i := by
  have r := hn.eqTrans ((IPRA.add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)
  have l := Order.le_of_lt_succ (lt_congr (.eqRefl _) r hi)
  ipra_rw [(succ_eq_add_one i).eqTrans (IPRA.add_comm _ _)] using [subst_row]
  exact row_vertical_bottom _ _ _ hp hn l

#print axioms row_vertical_top
#print axioms row_vertical_bottom
#print axioms row_vertical_succ

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
