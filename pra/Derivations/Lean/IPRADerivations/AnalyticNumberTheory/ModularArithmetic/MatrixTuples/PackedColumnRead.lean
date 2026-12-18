import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPerturbation

/-! # Individual columns as one-column residue matrices

Reading a radix p^m digit commutes with matrix addition and with
multiplication on the left. Only the column index needs a bound. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m k i j : PTm n}

def column (p m A j : PTm n) := digit (pw p m) A j

ipra_subst column [subst_digit]

theorem column_lt (m A j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (column p m A j) (pw p m) :=
  (div_mod_at (Common.pos_of_one_le (pw_one_le hp m))).andE₂

theorem column_size (m A j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (column p m A j) (size p m one) :=
  lt_congr (.eqRefl _) (Common.pw_one _).eqSymm (column_lt m A j hp)

theorem column_at (A j : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry p m (column p m A j) i zero ≐ entry p m A i j := by
  refine Prf.eqTrans ?_ (entry_digit A j hp hi).eqSymm
  unfold entry column
  ipra_rw [zero_mul,zero_add] using [subst_digit]

theorem column_add (m A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] column p m (add p m k A B) j ≐
      add p m one (column p m A j) (column p m B j) := by
  refine ext hp (column_size _ _ _ hp) (add_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hc,hi] with [hp,hj] using [subst_entry,subst_column,subst_add]
  have e := le_antisymm (Order.le_of_lt_succ hc) (zero_le _)
  ipra_rw [e] using [subst_entry]
  refine (column_at _ _ hp hi).eqTrans ((add_at _ _ hp hi hj).eqTrans ?_)
  exact ((add_at _ _ hp hi (le_refl one)).eqTrans (congrAp2 remF
    (congrAdd (column_at _ _ hp hi) (column_at _ _ hp hi)) (.eqRefl _))).eqSymm

theorem dot_column (m l A B i j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] dot p m l A (column p l B j) i zero ≐ dot p m l A B i j := by
  unfold dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] with [hp] using [subst_args,subst_column]
  exact (factor_at _ _ _ _ _ _ _ _).eqTrans ((congrMul (.eqRefl _) (column_at _ _ hp ha)).eqTrans
    (factor_at _ _ _ _ _ _ _ _).eqSymm)

theorem column_mul (m l A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] column p m (mul p m l k A B) j ≐
      mul p m l one A (column p l B j) := by
  refine ext hp (column_size _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hc,hi] with [hp,hj] using [subst_entry,subst_column,subst_mul]
  have e := le_antisymm (Order.le_of_lt_succ hc) (zero_le _)
  ipra_rw [e] using [subst_entry]
  refine (column_at _ _ hp hi).eqTrans ((mul_at _ _ _ hp hi hj).eqTrans ?_)
  exact ((mul_at _ _ _ hp hi (le_refl one)).eqTrans
    (congrAp2 remF (dot_column _ _ _ _ _ _ hp) (.eqRefl _))).eqSymm

#print axioms column_add
#print axioms column_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
