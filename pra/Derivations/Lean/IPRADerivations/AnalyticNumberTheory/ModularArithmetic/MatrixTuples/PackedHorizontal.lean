import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedVerticalEntries
import IPRADerivations.Foundations.RuntimeWordAppend

/-! # Horizontal concatenation paired with a vertical concatenation

A split after m columns in the left argument must match a split after
m rows in the right argument. Only the first block of columns needs
a size bound, to avoid a carry into the second block. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append append_quotient digit_before subst_append)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_quotient)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_congr rem_add_rems)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N l m t d i j L : PTm n}

def horizontal (p N m L R : PTm n) := append (pw p N) m L R

ipra_subst horizontal [subst_append]

theorem horizontal_left (L R : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry p N (horizontal p N m L R) i j ≐ entry p N L i j :=
  (entry_digit _ _ hp hi).eqTrans ((coef_congr (.eqRefl _)
    (digit_before _ _ _ _ _ (pw_one_le hp N) hj) (.eqRefl _)).eqTrans (entry_digit _ _ hp hi).eqSymm)

theorem horizontal_right (R j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hl : Γ ⊢[PRAAx] lt L (size p N m)) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry p N (horizontal p N m L R) i (m+j) ≐ entry p N R i j := by
  have h := pw_one_le hp N
  have e := (digit_quotient (horizontal p N m L R) m j h).eqSymm.eqTrans
    (coef_congr (.eqRefl _) (append_quotient _ _ _ _ h hl) (.eqRefl _))
  exact (entry_digit _ _ hp hi).eqTrans
    ((coef_congr (.eqRefl _) e (.eqRefl _)).eqTrans (entry_digit _ _ hp hi).eqSymm)

theorem dot_horizontal_vertical (R F V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] l ≐ m+t) (hl : Γ ⊢[PRAAx] lt L (size p N m))
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] dot p N l (horizontal p N m L R) (vertical p m t d F V) i j ≐
      dot p N m L F i j + dot p N t R V i j := by
  unfold dot
  refine (congrAp2 _ hn (.eqRefl _)).eqTrans
    ((sum_split _ m t _).eqTrans (congrAdd (sum_congr_bounded _ _ _ _ _ ?_)
      (sum_congr_bounded _ _ _ _ _ ?_)))
  · ipra_enter [ha] with [hp,hn,hi,hj] using [subst_args,subst_horizontal,subst_vertical]
    exact (factor_at _ _ _ _ _ _ _ _).eqTrans ((congrMul (horizontal_left _ _ hp hi ha)
      (vertical_top _ _ hp hn ha hj)).eqTrans (factor_at _ _ _ _ _ _ _ _).eqSymm)
  · ipra_enter [ha] with [hp,hn,hl,hi,hj] using
      [subst_size,subst_args,subst_horizontal,subst_vertical]
    exact (inst2_offB_pair _ _ _ _).eqTrans ((factor_at _ _ _ _ _ _ _ _).eqTrans
      ((congrMul (horizontal_right _ _ hp hl hi) (vertical_bottom _ _ hp hn ha hj)).eqTrans
        (factor_at _ _ _ _ _ _ _ _).eqSymm))

theorem mul_horizontal_vertical (d R F V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] l ≐ m+t) (hl : Γ ⊢[PRAAx] lt L (size p N m)) :
    Γ ⊢[PRAAx] mul p N l d (horizontal p N m L R) (vertical p m t d F V) ≐
      add p N d (mul p N m d L F) (mul p N t d R V) := by
  refine ext hp (mul_lt _ _ _ _ _ hp) (add_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hn,hl] using
    [subst_size,subst_entry,subst_mul,subst_horizontal,subst_vertical,subst_add]
  refine (mul_at _ _ _ hp hi hj).eqTrans
    ((congrAp2 remF (dot_horizontal_vertical _ _ _ hp hn hl hi hj) (.eqRefl _)).eqTrans ?_)
  exact (rem_add_rems _ _ (Common.pos_of_one_le hp)).eqTrans
    ((add_at _ _ hp hi hj).eqTrans (congrAp2 remF
      (congrAdd (mul_at _ _ _ hp hi hj) (mul_at _ _ _ hp hi hj)) (.eqRefl _))).eqSymm

#print axioms mul_horizontal_vertical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
