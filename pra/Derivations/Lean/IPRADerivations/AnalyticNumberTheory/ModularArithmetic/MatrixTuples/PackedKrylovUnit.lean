import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovLine

/-! # The first column of a transposed companion is cyclic -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open GRH (coef_congr word_ext)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A B i j : PTm n}

theorem column_eq (p N j : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] column p N A j ≐ column p N B j :=
  coef_congr (.eqRefl _) e (.eqRefl _)

theorem first_unit_column (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] fixesFirst p N A) :
    Γ ⊢[PRAAx] column p N A zero ≐ column p N (unit p N) zero := by
  have u := le_trans Common.one_le_two hp
  refine ext u (column_size _ _ _ u) (column_size _ _ _ u) ?_
  unfold agree sameColumn
  ipra_enter [hz,hi] with [hp,u,hn,h] using [subst_entry,subst_column,subst_unit,subst_fixesFirst]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  exact (column_at _ _ u hi).eqTrans ((fixesFirst_at h hi).eqTrans
    ((unit_at hp hi hn).eqSymm.eqTrans (column_at _ _ u hi).eqSymm))

theorem transposed_companion_column (hp : Γ ⊢[PRAAx] le two p)
    (c : Γ ⊢[PRAAx] companion p N (transpose p N N A)) (hj : Γ ⊢[PRAAx] lt (succ j) N) :
    Γ ⊢[PRAAx] column p N A j ≐ column p N (unit p N) (succ j) := by
  have u := le_trans Common.one_le_two hp
  refine ext u (column_size _ _ _ u) (column_size _ _ _ u) ?_
  unfold agree sameColumn
  ipra_enter [hz,hi] with [hp,u,c,hj] using [subst_entry,subst_column,subst_unit,subst_companion,subst_transpose]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  refine (column_at _ _ u hi).eqTrans ((transpose_at _ u (le_of_lt hj) hi).eqSymm.eqTrans ?_)
  exact (companion_at c hj hi).eqTrans ((unit_at hp hi hj).eqSymm.eqTrans (column_at _ _ u hi).eqSymm)

theorem transposed_companion_cyclic (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (c : Γ ⊢[PRAAx] companion p N (transpose p N N A))
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] column p N (cyclicColumns p N A) j ≐ column p N (unit p N) j := by
  ipra_induct_upto j using [subst_column,subst_unit,subst_cyclicColumns]
  · have hn := le_trans (Common.one_le_succ _) hj
    exact first_unit_column hp hn (cyclicColumns_first _ hp hn)
  ipra_step [ih,hk] with [hp,ha,c,hj] using
    [subst_column,subst_unit,subst_cyclicColumns,subst_size,subst_companion,subst_transpose]
  have u := le_trans Common.one_le_two hp
  have a := lt_of_le_of_lt hk hj
  refine (cyclicColumns_step u ha a).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) ih).eqTrans ?_)
  exact (column_mul _ _ _ _ u (le_of_lt a)).eqSymm.eqTrans
    ((column_eq _ _ _ (mul_unit hp ha)).eqTrans (transposed_companion_column hp c a))

theorem cyclicColumns_unit (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (c : Γ ⊢[PRAAx] companion p N (transpose p N N A)) :
    Γ ⊢[PRAAx] cyclicColumns p N A ≐ unit p N := by
  have u := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift (pw p N)) (Syn.shift (cyclicColumns p N A)) (var 0) ≐
      digit (Syn.shift (pw p N)) (Syn.shift (unit p N)) (var 0)) := by
    ipra_enter [hj] with [hp,ha,c] using [subst_digit,subst_unit,subst_cyclicColumns,subst_size,
      subst_companion,subst_transpose]
    exact transposed_companion_cyclic hp ha c hj
  exact word_ext (pw_one_le u _) (cyclicColumns_lt _ _ u) (unit_lt _ u) (e.allOpen.wk.impE .hyp0)

#print axioms first_unit_column
#print axioms transposed_companion_column
#print axioms cyclicColumns_unit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
