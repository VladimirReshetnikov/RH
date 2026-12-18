import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRows
import IPRADerivations.Core.InductTactics

/-! # First-row uniqueness for a rectangular companion intertwiner

The rows before the last are the shifted coordinate rows. For a
rectangular intertwiner, multiplying one row by the right matrix gives the
next. No restriction on the last row or the modulus is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d i j B A C : PTm n}

def shiftRow (p d B i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    entry (Syn.shift p) (Syn.shift d) (Syn.shift B) (Syn.shift i) (var 0) ≐ eqb (succ (Syn.shift i)) (var 0))

def companion (p d B : PTm n) :=
  Fm.all (lt (succ (var 0)) (Syn.shift d) ⟶ shiftRow (Syn.shift p) (Syn.shift d) (Syn.shift B) (var 0))

def commutes (p d B A : PTm n) := mul p d d d A B ≐ mul p d d d B A

ipra_subst shiftRow [Syn.shift_subst,Syn.subst_shift,subst_entry]
ipra_subst companion [Syn.shift_subst,Syn.subst_shift,subst_shiftRow]
ipra_subst commutes [subst_mul]

theorem companion_at (h : Γ ⊢[PRAAx] companion p d B)
    (hi : Γ ⊢[PRAAx] lt (succ i) d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p d B i j ≐ eqb (succ i) j := by
  have e : Γ ⊢[PRAAx] shiftRow p d B i := by
    unfold companion at h
    ipra_elim h at i with [hi] using [subst_shiftRow]
  unfold shiftRow at e
  ipra_elim e at j with [hj] using [subst_entry]

theorem companion_dot (A j : PTm n) (h : Γ ⊢[PRAAx] companion p d B)
    (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] dot p d d B A i j ≐ entry p d A (succ i) j := by
  unfold dot
  refine (sum_supported_at _ hi ?_).eqTrans ((factor_at _ _ _ _ _ _ _ _).eqTrans ?_)
  · ipra_enter [ha,ne] with [h,hi] using [subst_args,subst_companion]
    exact (factor_at _ _ _ _ _ _ _ _).eqTrans
      (mul_eq_zero_of_left ((companion_at h hi ha).eqTrans (eqb_of_ne ne)))
  exact (congrMul ((companion_at h hi hi).eqTrans (eqb_of_eq (.eqRefl _))) (.eqRefl _)).eqTrans
    (one_mul _)

theorem companion_shift_rect (t A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] companion p d B) (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] row p d t (mul p d d t B A) i ≐ row p d t A (succ i) := by
  refine ext hp (column_size _ _ _ hp) (column_size _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hc,hj] with [hp,hi,h] using [subst_entry,subst_row,subst_mul,subst_companion]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hc) (zero_le _)] using [subst_entry]
  have l := le_of_lt hi
  refine (row_at _ hp l hj).eqTrans ((mul_at _ _ _ hp l hj).eqTrans ?_)
  exact (congrAp2 remF (companion_dot _ _ h hi) (.eqRefl _)).eqTrans
    ((rem_of_lt (Common.pos_of_one_le hp) (entry_lt _ _ _ _ hp)).eqTrans (row_at _ hp hi hj).eqSymm)

theorem companion_shift (A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] companion p d B) (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] row p d d (mul p d d d B A) i ≐ row p d d A (succ i) :=
  companion_shift_rect _ _ hp h hi

variable {t T : PTm n}

theorem companion_next (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] companion p d B)
    (ha : Γ ⊢[PRAAx] mul p d d t B A ≐ mul p d t t A T) (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] row p d t A (succ i) ≐ mul p t t one (transpose p t t T) (row p d t A i) :=
  (companion_shift_rect _ _ hp h hi).eqSymm.eqTrans ((row_eq _ _ _ _ ha).eqTrans
    (row_mul _ _ _ _ hp (le_of_lt hi)))

theorem commutes_next (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] companion p d B)
    (ha : Γ ⊢[PRAAx] commutes p d B A) (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] row p d d A (succ i) ≐ mul p d d one (transpose p d d B) (row p d d A i) :=
  companion_next hp h ha.eqSymm hi

theorem companion_rect_row (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] companion p d B)
    (ha : Γ ⊢[PRAAx] mul p d d t B A ≐ mul p d t t A T) (hc : Γ ⊢[PRAAx] mul p d d t B C ≐ mul p d t t C T)
    (e : Γ ⊢[PRAAx] row p d t A zero ≐ row p d t C zero) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] row p d t A i ≐ row p d t C i := by
  ipra_induct_upto i using [subst_row]
  · exact e
  ipra_step [ih,hj] with [hp,h,ha,hc,hi] using [subst_row,subst_companion,subst_mul]
  have a := lt_of_le_of_lt hj hi
  exact (companion_next hp h ha a).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) ih).eqTrans (companion_next hp h hc a).eqSymm)

theorem companion_rect_unique (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] companion p d B)
    (ha : Γ ⊢[PRAAx] lt A (size p d t)) (hc : Γ ⊢[PRAAx] lt C (size p d t))
    (ea : Γ ⊢[PRAAx] mul p d d t B A ≐ mul p d t t A T) (ec : Γ ⊢[PRAAx] mul p d d t B C ≐ mul p d t t C T)
    (e : Γ ⊢[PRAAx] row p d t A zero ≐ row p d t C zero) :
    Γ ⊢[PRAAx] A ≐ C := by
  refine ext_rows hp ha hc ?_
  unfold agreeRows
  ipra_enter [hi] with [hp,h,ea,ec,e] using [subst_row,subst_companion,subst_mul]
  exact companion_rect_row hp h ea ec e hi

theorem commutes_row (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] companion p d B)
    (ha : Γ ⊢[PRAAx] commutes p d B A) (hc : Γ ⊢[PRAAx] commutes p d B C)
    (e : Γ ⊢[PRAAx] row p d d A zero ≐ row p d d C zero) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] row p d d A i ≐ row p d d C i :=
  companion_rect_row hp h ha.eqSymm hc.eqSymm e hi

theorem companion_unique (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] companion p d B)
    (ha : Γ ⊢[PRAAx] lt A (size p d d)) (hc : Γ ⊢[PRAAx] lt C (size p d d))
    (ea : Γ ⊢[PRAAx] commutes p d B A) (ec : Γ ⊢[PRAAx] commutes p d B C)
    (e : Γ ⊢[PRAAx] row p d d A zero ≐ row p d d C zero) :
    Γ ⊢[PRAAx] A ≐ C :=
  companion_rect_unique hp h ha hc ea.eqSymm ec.eqSymm e

#print axioms companion_rect_unique
#print axioms companion_unique

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
