import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSpliceParts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedVerticalOps

/-! # Splicing preserves initial rows and the first coordinate summand -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d t i j A B C : PTm n}

private theorem splice_head_entry {T : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t)
    (b : Γ ⊢[PRAAx] companion p t B) (s : Γ ⊢[PRAAx] companion p t T)
    (hi : Γ ⊢[PRAAx] lt (succ i) N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry p N (splice p N d t C B) i j ≐ entry p N (splice p N d t C T) i j := by
  have u := le_trans Common.one_le_two hp
  ipra_cases (lt_or_le j d) as [left,right] with [hp,u,hn,b,s,hi,hj]
  · exact (horizontal_left _ _ u (le_of_lt hi) left).eqTrans (horizontal_left _ _ u (le_of_lt hi) left).eqSymm
  have j' := offset_lt hn hj right
  ipra_rw [eq_add_of_le right] using [subst_entry]
  ipra_cases (lt_or_le i d) as [top,bot] with [hp,u,hn,b,s,hi,j']
  · exact (splice_upper _ _ hp hn top j').eqTrans (splice_upper _ _ hp hn top j').eqSymm
  have i' : le d i :: le d j :: Γ ⊢[PRAAx] lt (succ (monus i d)) t := by ipra_le! with [hn,hi,eq_add_of_le bot]
  ipra_rw [eq_add_of_le bot] using [subst_entry]
  exact (splice_right _ _ u hn (le_of_lt i') j').eqTrans ((companion_at b i' j').eqTrans
    ((companion_at s i' j').eqSymm.eqTrans (splice_right _ _ u hn (le_of_lt i') j').eqSymm))

theorem splice_head {T : PTm n} (C : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (b : Γ ⊢[PRAAx] companion p t B) (s : Γ ⊢[PRAAx] companion p t T) :
    Γ ⊢[PRAAx] sameHead p N (splice p N d t C B) (splice p N d t C T) := by
  have u := le_trans Common.one_le_two hp
  unfold sameHead
  ipra_enter [hi] with [hp,u,hn,b,s] using [subst_row,subst_splice,subst_companion]
  refine ext u (column_size _ _ _ u) (column_size _ _ _ u) ?_
  unfold agree sameColumn
  ipra_enter [hz,hj] with [hp,u,hn,b,s,hi] using [subst_entry,subst_row,subst_splice,subst_companion]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  exact (row_at _ u (le_of_lt hi) hj).eqTrans ((splice_head_entry hp hn b s hi hj).eqTrans
    (row_at _ u (le_of_lt hi) hj).eqSymm)

theorem first_inclusion_row (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] row p N d (vertical p d t d (unit p d) zero) zero ≐ row p d d (unit p d) zero := by
  refine ext hp (column_size _ _ _ hp) (column_size _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hz,hj] with [hp,hn,hd] using [subst_entry,subst_row,subst_vertical,subst_unit]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  exact (row_at _ hp (top_index hn hd) hj).eqTrans ((vertical_top _ _ hp hn hd hj).eqTrans
    (row_at _ hp hd hj).eqSymm)

theorem first_inclusion_mul (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hc : Γ ⊢[PRAAx] lt C (size p d d)) :
    Γ ⊢[PRAAx] mul p N d d (vertical p d t d (unit p d) zero) C ≐ vertical p d t d C zero := by
  have u := le_trans Common.one_le_two hp
  exact (vertical_mul_right _ _ _ _ _ u hn).eqTrans
    (vertical_eq _ _ _ _ (unit_mul hp hc) (zero_mul_matrix _ _ _ _ u))

#print axioms splice_head
#print axioms first_inclusion_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
