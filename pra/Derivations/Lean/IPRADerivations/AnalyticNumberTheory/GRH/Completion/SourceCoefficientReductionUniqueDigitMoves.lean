import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiEuler
import IPRADerivations.Combinatorics.LegendreDigits

/-!
# Digits of a number after adding or removing one power of the radix, and after moving one unit

At a positive radix `b`, `dg b l x` is the digit of `x` at the position `l`. This module computes
the digits of `x + b ^ l`, of `x - b ^ l`, and of the two numbers `x + δ` and `x - δ` with
`δ = b ^ hi - b ^ lo` for two positions `lo < hi`. In the Kronecker coding of monomials, `x + δ`
replaces one factor `x_lo` by `x_hi` and `x - δ` replaces one factor `x_hi` by `x_lo`; these are the
degrees that the column-raising derivation and the lowering operator read.

Proved, for arbitrary terms in an arbitrary context, at a radix `b ≐ succ (pred b)` and for an
arbitrary number `x` (no condition on the other digits):

* `add_power_low`: the digits of `x + b ^ l` below `l` are those of `x`;
* `add_power_at`, `add_power_high`: if the digit of `x` at `l` is below `b - 1`, the digit of
  `x + b ^ l` at `l` is one more and the digits above `l` are those of `x`;
* `add_power_carry`: if the digit of `x` at `l` is `b - 1`, the digit of `x + b ^ l` at `l` is zero;
* `power_le_of_digit`: if the digit of `x` at `l` is positive, `b ^ l ≤ x`;
* `sub_power_at`, `sub_power_low`, `sub_power_high`: if the digit of `x` at `l` is positive, the
  digit of `x - b ^ l` at `l` is one less and all other digits are those of `x`;
* `sub_power_borrow`: if `b ^ l ≤ x` and the digit of `x` at `l` is zero, the digit of `x - b ^ l`
  at `l` is `b - 1`.

For `lo < hi` and `δ = moveShift b lo hi = b ^ hi - b ^ lo`:

* `plus_move_hi`, `plus_move_lo`, `plus_move_other`: if the digit of `x` at `lo` is positive and
  the digit at `hi` is below `b - 1`, then `x + δ` has one more at `hi`, one less at `lo` and the
  digits of `x` elsewhere;
* `plus_move_borrow`: if the digit of `x` at `lo` is zero, the digit of `x + δ` at `lo` is `b - 1`;
* `plus_move_carry`: if the digit of `x` at `lo` is positive and the digit at `hi` is `b - 1`, the
  digit of `x + δ` at `hi` is zero;
* `minus_move_hi`, `minus_move_lo`, `minus_move_other`: if the digit of `x` at `hi` is positive and
  the digit at `lo` is below `b - 1`, then `x - δ` has one less at `hi`, one more at `lo` and the
  digits of `x` elsewhere;
* `minus_move_carry`: if the digit of `x` at `hi` is positive and the digit at `lo` is `b - 1`, the
  digit of `x - δ` at `lo` is zero;
* `minus_plus`, `plus_minus`: the two moves are inverse to each other where they are defined;
* `label_lt`: `pairT a k < pairT a (k + 1)`, so the statements apply to the labels of two adjacent
  columns of one row.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueDigitMoves

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (quo_quo)
open LeanProofs.IPRA.Probability.ProductPower (dg div_eq' rem_lt'' dg_low)
open SourceCoefficientReductionSemiEuler (digit_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Adding one power -/

section Power

variable (b l x : PTm n)

/-- Every digit is below the radix. -/
theorem digit_lt (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) : Γ ⊢[PRAAx] lt (dg b l x) b := rem_lt'' hb _

private theorem quo_add_power (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] quo (x + pw b l) (pw b l) ≐ quo x (pw b l) + one :=
  (congrAp2 quoF (congrAdd (.eqRefl x) (Common.mul_one_right' _)) (.eqRefl _)).eqTrans
    (Division.div_mod_add_mul (x := x) (k := one) (Common.pos_pw hb l)).andE₁

/-- The digits of `x + b ^ l` below `l` are those of `x`. -/
theorem add_power_low (j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hj : Γ ⊢[PRAAx] lt j l) :
    Γ ⊢[PRAAx] dg b j (x + pw b l) ≐ dg b j x := by
  have dx := div_eq' (t := x) (Common.pos_pw hb l)
  have moved : Γ ⊢[PRAAx] x + pw b l ≐ (quo x (pw b l) + one) * pw b l + rem x (pw b l) :=
    (congrAdd dx (.eqRefl _)).eqTrans (by ipra_ring)
  exact (digit_congr b j moved).eqTrans
    ((dg_low hb hj).eqTrans ((dg_low hb hj).eqSymm.eqTrans (digit_congr b j dx.eqSymm)))

private theorem succ_split (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (h : Γ ⊢[PRAAx] lt (succ (dg b l x)) b) :
    Γ ⊢[PRAAx] (quo (quo x (pw b l) + one) b ≐ quo (quo x (pw b l)) b) ⋏
      (rem (quo x (pw b l) + one) b ≐ succ (dg b l x)) := by
  have div := div_mod_at (x := quo x (pw b l)) hb
  have decomposed : Γ ⊢[PRAAx] quo x (pw b l) + one ≐ b * quo (quo x (pw b l)) b + succ (dg b l x) :=
    (congrAdd div.andE₁ (.eqRefl one)).eqTrans (by ipra_ring)
  exact div_mod_unique_at hb decomposed h

/-- If the digit of `x` at `l` is below `b - 1`, the digit of `x + b ^ l` at `l` is one more. -/
theorem add_power_at (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (h : Γ ⊢[PRAAx] lt (succ (dg b l x)) b) :
    Γ ⊢[PRAAx] dg b l (x + pw b l) ≐ succ (dg b l x) :=
  (congrAp2 remF (quo_add_power b l x hb) (.eqRefl b)).eqTrans (succ_split b l x hb h).andE₂

/-- If the digit of `x` at `l` is `b - 1`, the digit of `x + b ^ l` at `l` is zero. -/
theorem add_power_carry (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (h : Γ ⊢[PRAAx] succ (dg b l x) ≐ b) :
    Γ ⊢[PRAAx] dg b l (x + pw b l) ≐ zero := by
  have div := div_mod_at (x := quo x (pw b l)) hb
  have decomposed : Γ ⊢[PRAAx] quo x (pw b l) + one ≐ b * succ (quo (quo x (pw b l)) b) + zero := by
    ipra_lc natEq div.andE₁ + natEq h
  exact (congrAp2 remF (quo_add_power b l x hb) (.eqRefl b)).eqTrans
    (div_mod_unique_at hb decomposed (Order.zero_lt_of_eq_succ hb)).andE₂

private theorem quo_split (j w : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hj : Γ ⊢[PRAAx] lt l j) :
    Γ ⊢[PRAAx] quo w (pw b j) ≐ quo (quo (quo w (pw b l)) b) (pw b (monus j (succ l))) := by
  have factor : Γ ⊢[PRAAx] pw b j ≐ pw b l * pw b (succ (monus j (succ l))) :=
    (congrPw (.eqRefl b) ((eq_add_of_le hj).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] succ l + monus j (succ l) ≐ l + succ (monus j (succ l))))).eqTrans
      (pw_add b l _)
  have top : Γ ⊢[PRAAx] pw b (succ (monus j (succ l))) ≐ b * pw b (monus j (succ l)) :=
    (pw_succ b _).eqTrans (mul_comm _ _)
  exact (congrAp2 quoF (.eqRefl w) factor).eqTrans
    ((quo_quo (Common.pos_pw hb l) (Common.pos_pw hb _) w).eqSymm.eqTrans
      ((congrAp2 quoF (.eqRefl _) top).eqTrans
        (quo_quo hb (Common.pos_pw hb _) _).eqSymm))

/-- If the digit of `x` at `l` is below `b - 1`, the digits of `x + b ^ l` above `l` are those of
`x`. -/
theorem add_power_high (j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] lt (succ (dg b l x)) b) (hj : Γ ⊢[PRAAx] lt l j) :
    Γ ⊢[PRAAx] dg b j (x + pw b l) ≐ dg b j x := by
  have inner : Γ ⊢[PRAAx] quo (quo (x + pw b l) (pw b l)) b ≐ quo (quo x (pw b l)) b :=
    (congrAp2 quoF (quo_add_power b l x hb) (.eqRefl b)).eqTrans (succ_split b l x hb h).andE₁
  exact congrAp2 remF
    ((quo_split b l j (x + pw b l) hb hj).eqTrans
      ((congrAp2 quoF inner (.eqRefl _)).eqTrans (quo_split b l j x hb hj).eqSymm)) (.eqRefl b)

/-! ## Removing one power -/

/-- If the digit of `x` at `l` is positive, `b ^ l ≤ x`. -/
theorem power_le_of_digit (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (h : Γ ⊢[PRAAx] lt zero (dg b l x)) :
    Γ ⊢[PRAAx] le (pw b l) x := by
  refine .orE (lt_or_le x (pw b l)) ?_ Prf.hyp0
  have small : lt x (pw b l) :: Γ ⊢[PRAAx] lt x (pw b l) := Prf.hyp0
  have quotient := (Division.div_mod_of_lt (Common.pos_pw hb.wk l) small).andE₁
  have digit : lt x (pw b l) :: Γ ⊢[PRAAx] dg b l x ≐ zero :=
    (congrAp2 remF quotient (.eqRefl b)).eqTrans (rem_zero b)
  exact lt_irrefl zero _ (lt_congr (.eqRefl zero) digit h.wk)

private theorem restore (hle : Γ ⊢[PRAAx] le (pw b l) x) : Γ ⊢[PRAAx] monus x (pw b l) + pw b l ≐ x :=
  (add_comm _ _).eqTrans (eq_add_of_le hle).eqSymm

private theorem no_carry (z : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] lt zero (dg b l (z + pw b l))) : Γ ⊢[PRAAx] lt (succ (dg b l z)) b := by
  refine .orE (lt_or_eq_of_le (digit_lt b l z hb)) Prf.hyp0 ?_
  exact lt_irrefl zero _ (lt_congr (.eqRefl zero) (add_power_carry b l z hb.wk Prf.hyp0) h.wk)

/-- If the digit of `x` at `l` is positive, the digit of `x - b ^ l` at `l` is one less. -/
theorem sub_power_at (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (h : Γ ⊢[PRAAx] lt zero (dg b l x)) :
    Γ ⊢[PRAAx] succ (dg b l (monus x (pw b l))) ≐ dg b l x := by
  have back := restore b l x (power_le_of_digit b l x hb h)
  have h' : Γ ⊢[PRAAx] lt zero (dg b l (monus x (pw b l) + pw b l)) :=
    lt_congr (.eqRefl _) (digit_congr b l back.eqSymm) h
  exact (add_power_at b l _ hb (no_carry b l _ hb h')).eqSymm.eqTrans (digit_congr b l back)

/-- If `b ^ l ≤ x`, the digits of `x - b ^ l` below `l` are those of `x`. -/
theorem sub_power_low (j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hle : Γ ⊢[PRAAx] le (pw b l) x)
    (hj : Γ ⊢[PRAAx] lt j l) : Γ ⊢[PRAAx] dg b j (monus x (pw b l)) ≐ dg b j x :=
  (add_power_low b l _ j hb hj).eqSymm.eqTrans (digit_congr b j (restore b l x hle))

/-- If the digit of `x` at `l` is positive, the digits of `x - b ^ l` above `l` are those of `x`. -/
theorem sub_power_high (j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] lt zero (dg b l x)) (hj : Γ ⊢[PRAAx] lt l j) :
    Γ ⊢[PRAAx] dg b j (monus x (pw b l)) ≐ dg b j x := by
  have back := restore b l x (power_le_of_digit b l x hb h)
  have h' : Γ ⊢[PRAAx] lt zero (dg b l (monus x (pw b l) + pw b l)) :=
    lt_congr (.eqRefl _) (digit_congr b l back.eqSymm) h
  exact (add_power_high b l _ j hb (no_carry b l _ hb h') hj).eqSymm.eqTrans (digit_congr b j back)

/-- If `b ^ l ≤ x` and the digit of `x` at `l` is zero, the digit of `x - b ^ l` at `l` is
`b - 1`. -/
theorem sub_power_borrow (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hle : Γ ⊢[PRAAx] le (pw b l) x)
    (h : Γ ⊢[PRAAx] dg b l x ≐ zero) : Γ ⊢[PRAAx] succ (dg b l (monus x (pw b l))) ≐ b := by
  have back := restore b l x hle
  refine .orE (lt_or_eq_of_le (digit_lt b l (monus x (pw b l)) hb)) ?_ Prf.hyp0
  have grown := (add_power_at b l (monus x (pw b l)) hb.wk Prf.hyp0).eqSymm.eqTrans
    ((digit_congr b l back.wk).eqTrans h.wk)
  exact succ_ne_zero' _ grown

end Power

/-! ## Moving one unit between two positions -/

/-- The difference `b ^ hi - b ^ lo` of the degrees of the two variables. -/
def moveShift (b lo hi : PTm n) : PTm n := monus (pw b hi) (pw b lo)

ipra_subst moveShift [PTm.subst_monus, pw, subst_ap2]

section Move

variable (b lo hi x : PTm n)

private theorem powers_ordered (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi) :
    Γ ⊢[PRAAx] le (pw b lo) (pw b hi) :=
  pw_le_pw_exp (Common.one_le_of_pos hb) (le_of_lt hl)

/-- `b ^ lo + δ = b ^ hi`. -/
theorem shift_exact (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi) :
    Γ ⊢[PRAAx] pw b lo + moveShift b lo hi ≐ pw b hi :=
  (eq_add_of_le (powers_ordered b lo hi hb hl)).eqSymm

/-- `x + δ = (x + b ^ hi) - b ^ lo`. -/
theorem plus_move_eq (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi) :
    Γ ⊢[PRAAx] x + moveShift b lo hi ≐ monus (x + pw b hi) (pw b lo) := by
  have exact := shift_exact b lo hi hb hl
  have whole : Γ ⊢[PRAAx] x + pw b hi ≐ (x + moveShift b lo hi) + pw b lo := by
    ipra_lc -natEq exact
  exact ((congrMonus whole (.eqRefl _)).eqTrans (add_monus _ _)).eqSymm

private theorem lifted_lo (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi) :
    Γ ⊢[PRAAx] dg b lo (x + pw b hi) ≐ dg b lo x := add_power_low b hi x lo hb hl

private theorem lifted_le (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi) :
    Γ ⊢[PRAAx] le (pw b lo) (x + pw b hi) :=
  le_trans (powers_ordered b lo hi hb hl) (le_add_left _ _)

/-- A legitimate move up: the digit at `hi` grows by one. -/
theorem plus_move_hi (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi)
    (hlo : Γ ⊢[PRAAx] lt zero (dg b lo x)) (hhi : Γ ⊢[PRAAx] lt (succ (dg b hi x)) b) :
    Γ ⊢[PRAAx] dg b hi (x + moveShift b lo hi) ≐ succ (dg b hi x) := by
  have lifted : Γ ⊢[PRAAx] lt zero (dg b lo (x + pw b hi)) :=
    lt_congr (.eqRefl _) (lifted_lo b lo hi x hb hl).eqSymm hlo
  exact (digit_congr b hi (plus_move_eq b lo hi x hb hl)).eqTrans
    ((sub_power_high b lo (x + pw b hi) hi hb lifted hl).eqTrans (add_power_at b hi x hb hhi))

/-- A legitimate move up: the digit at `lo` drops by one. -/
theorem plus_move_lo (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi)
    (hlo : Γ ⊢[PRAAx] lt zero (dg b lo x)) :
    Γ ⊢[PRAAx] succ (dg b lo (x + moveShift b lo hi)) ≐ dg b lo x := by
  have lifted : Γ ⊢[PRAAx] lt zero (dg b lo (x + pw b hi)) :=
    lt_congr (.eqRefl _) (lifted_lo b lo hi x hb hl).eqSymm hlo
  exact (congrSucc (digit_congr b lo (plus_move_eq b lo hi x hb hl))).eqTrans
    ((sub_power_at b lo (x + pw b hi) hb lifted).eqTrans (lifted_lo b lo hi x hb hl))

/-- A legitimate move up leaves the digits at the other positions. -/
theorem plus_move_other (j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi)
    (hlo : Γ ⊢[PRAAx] lt zero (dg b lo x)) (hhi : Γ ⊢[PRAAx] lt (succ (dg b hi x)) b)
    (hj₁ : Γ ⊢[PRAAx] neg (j ≐ lo)) (hj₂ : Γ ⊢[PRAAx] neg (j ≐ hi)) :
    Γ ⊢[PRAAx] dg b j (x + moveShift b lo hi) ≐ dg b j x := by
  have lifted : Γ ⊢[PRAAx] lt zero (dg b lo (x + pw b hi)) :=
    lt_congr (.eqRefl _) (lifted_lo b lo hi x hb hl).eqSymm hlo
  have first : Γ ⊢[PRAAx] dg b j (x + pw b hi) ≐ dg b j x :=
    .orE (lt_or_le j hi) (add_power_low b hi x j hb.wk Prf.hyp0)
      (add_power_high b hi x j hb.wk hhi.wk (Order.lt_of_le_of_ne Prf.hyp0 (Order.ne_symm hj₂.wk)))
  have second : Γ ⊢[PRAAx] dg b j (monus (x + pw b hi) (pw b lo)) ≐ dg b j (x + pw b hi) :=
    .orE (lt_or_le j lo) (sub_power_low b lo _ j hb.wk (lifted_le b lo hi x hb hl).wk Prf.hyp0)
      (sub_power_high b lo _ j hb.wk lifted.wk (Order.lt_of_le_of_ne Prf.hyp0 (Order.ne_symm hj₁.wk)))
  exact (digit_congr b j (plus_move_eq b lo hi x hb hl)).eqTrans (second.eqTrans first)

/-- A move up from a number without a unit at `lo` leaves the digit `b - 1` at `lo`. -/
theorem plus_move_borrow (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi)
    (hlo : Γ ⊢[PRAAx] dg b lo x ≐ zero) : Γ ⊢[PRAAx] succ (dg b lo (x + moveShift b lo hi)) ≐ b :=
  (congrSucc (digit_congr b lo (plus_move_eq b lo hi x hb hl))).eqTrans
    (sub_power_borrow b lo (x + pw b hi) hb (lifted_le b lo hi x hb hl)
      ((lifted_lo b lo hi x hb hl).eqTrans hlo))

/-- A move up into a full digit at `hi` leaves the digit zero at `hi`. -/
theorem plus_move_carry (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi)
    (hlo : Γ ⊢[PRAAx] lt zero (dg b lo x)) (hhi : Γ ⊢[PRAAx] succ (dg b hi x) ≐ b) :
    Γ ⊢[PRAAx] dg b hi (x + moveShift b lo hi) ≐ zero := by
  have lifted : Γ ⊢[PRAAx] lt zero (dg b lo (x + pw b hi)) :=
    lt_congr (.eqRefl _) (lifted_lo b lo hi x hb hl).eqSymm hlo
  exact (digit_congr b hi (plus_move_eq b lo hi x hb hl)).eqTrans
    ((sub_power_high b lo (x + pw b hi) hi hb lifted hl).eqTrans (add_power_carry b hi x hb hhi))

/-- `x - δ = (x - b ^ hi) + b ^ lo` if the digit of `x` at `hi` is positive. -/
theorem minus_move_eq (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi)
    (hhi : Γ ⊢[PRAAx] lt zero (dg b hi x)) :
    Γ ⊢[PRAAx] monus x (moveShift b lo hi) ≐ monus x (pw b hi) + pw b lo := by
  have exact := shift_exact b lo hi hb hl
  have big := eq_add_of_le (power_le_of_digit b hi x hb hhi)
  have whole : Γ ⊢[PRAAx] x ≐ (monus x (pw b hi) + pw b lo) + moveShift b lo hi := by
    ipra_lc natEq big - natEq exact
  exact (congrMonus whole (.eqRefl _)).eqTrans (add_monus _ _)

private theorem dropped_lo (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi)
    (hhi : Γ ⊢[PRAAx] lt zero (dg b hi x)) : Γ ⊢[PRAAx] dg b lo (monus x (pw b hi)) ≐ dg b lo x :=
  sub_power_low b hi x lo hb (power_le_of_digit b hi x hb hhi) hl

/-- A legitimate move down: the digit at `lo` grows by one. -/
theorem minus_move_lo (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi)
    (hhi : Γ ⊢[PRAAx] lt zero (dg b hi x)) (hlo : Γ ⊢[PRAAx] lt (succ (dg b lo x)) b) :
    Γ ⊢[PRAAx] dg b lo (monus x (moveShift b lo hi)) ≐ succ (dg b lo x) := by
  have dropped := dropped_lo b lo hi x hb hl hhi
  have room : Γ ⊢[PRAAx] lt (succ (dg b lo (monus x (pw b hi)))) b :=
    lt_congr (congrSucc dropped.eqSymm) (.eqRefl b) hlo
  exact (digit_congr b lo (minus_move_eq b lo hi x hb hl hhi)).eqTrans
    ((add_power_at b lo _ hb room).eqTrans (congrSucc dropped))

/-- A legitimate move down: the digit at `hi` drops by one. -/
theorem minus_move_hi (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi)
    (hhi : Γ ⊢[PRAAx] lt zero (dg b hi x)) (hlo : Γ ⊢[PRAAx] lt (succ (dg b lo x)) b) :
    Γ ⊢[PRAAx] succ (dg b hi (monus x (moveShift b lo hi))) ≐ dg b hi x := by
  have dropped := dropped_lo b lo hi x hb hl hhi
  have room : Γ ⊢[PRAAx] lt (succ (dg b lo (monus x (pw b hi)))) b :=
    lt_congr (congrSucc dropped.eqSymm) (.eqRefl b) hlo
  exact (congrSucc ((digit_congr b hi (minus_move_eq b lo hi x hb hl hhi)).eqTrans
    (add_power_high b lo _ hi hb room hl))).eqTrans (sub_power_at b hi x hb hhi)

/-- A legitimate move down leaves the digits at the other positions. -/
theorem minus_move_other (j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi)
    (hhi : Γ ⊢[PRAAx] lt zero (dg b hi x)) (hlo : Γ ⊢[PRAAx] lt (succ (dg b lo x)) b)
    (hj₁ : Γ ⊢[PRAAx] neg (j ≐ lo)) (hj₂ : Γ ⊢[PRAAx] neg (j ≐ hi)) :
    Γ ⊢[PRAAx] dg b j (monus x (moveShift b lo hi)) ≐ dg b j x := by
  have dropped := dropped_lo b lo hi x hb hl hhi
  have room : Γ ⊢[PRAAx] lt (succ (dg b lo (monus x (pw b hi)))) b :=
    lt_congr (congrSucc dropped.eqSymm) (.eqRefl b) hlo
  have first : Γ ⊢[PRAAx] dg b j (monus x (pw b hi)) ≐ dg b j x :=
    .orE (lt_or_le j hi) (sub_power_low b hi x j hb.wk (power_le_of_digit b hi x hb hhi).wk Prf.hyp0)
      (sub_power_high b hi x j hb.wk hhi.wk (Order.lt_of_le_of_ne Prf.hyp0 (Order.ne_symm hj₂.wk)))
  have second : Γ ⊢[PRAAx] dg b j (monus x (pw b hi) + pw b lo) ≐ dg b j (monus x (pw b hi)) :=
    .orE (lt_or_le j lo) (add_power_low b lo _ j hb.wk Prf.hyp0)
      (add_power_high b lo _ j hb.wk room.wk (Order.lt_of_le_of_ne Prf.hyp0 (Order.ne_symm hj₁.wk)))
  exact (digit_congr b j (minus_move_eq b lo hi x hb hl hhi)).eqTrans (second.eqTrans first)

/-- A move down into a full digit at `lo` leaves the digit zero at `lo`. -/
theorem minus_move_carry (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hl : Γ ⊢[PRAAx] lt lo hi)
    (hhi : Γ ⊢[PRAAx] lt zero (dg b hi x)) (hlo : Γ ⊢[PRAAx] succ (dg b lo x) ≐ b) :
    Γ ⊢[PRAAx] dg b lo (monus x (moveShift b lo hi)) ≐ zero := by
  have dropped := dropped_lo b lo hi x hb hl hhi
  exact (digit_congr b lo (minus_move_eq b lo hi x hb hl hhi)).eqTrans
    (add_power_carry b lo _ hb ((congrSucc dropped).eqTrans hlo))

/-- Moving up and then down returns the number. -/
theorem plus_minus : Γ ⊢[PRAAx] monus (x + moveShift b lo hi) (moveShift b lo hi) ≐ x := add_monus _ _

/-- Moving down and then up returns the number, if its digit at `hi` is positive. -/
theorem minus_plus (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hhi : Γ ⊢[PRAAx] lt zero (dg b hi x)) :
    Γ ⊢[PRAAx] monus x (moveShift b lo hi) + moveShift b lo hi ≐ x :=
  (add_comm _ _).eqTrans
    (eq_add_of_le (le_trans (Common.monus_le_self _ _) (power_le_of_digit b hi x hb hhi))).eqSymm

end Move

/-- The labels of two adjacent columns of one row are ordered. -/
theorem label_lt (a k : PTm n) : Γ ⊢[PRAAx] lt (pairT a k) (pairT a (succ k)) :=
  Order.lt_of_le_of_ne (pairT_mono (le_refl a) (le_succ_self k))
    (.impI (.impE (Common.ne_of_lt (le_refl (succ k))).wk
      (LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap.pair_second Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueDigitMoves
