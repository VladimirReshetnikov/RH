import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueMoveCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiLowAddress
import IPRADerivations.Core.OrderTactics

/-!
# The order of the monomials that compares the last row first

For a radix `b`, a column bound `L` and a row count `Q`:

* `rowCode b L u e = Σ_{k < L} dg b (pairT u k) e · b ^ k` is the code of the digits of the row `u` of
  the monomial of degree `e`;
* `orderKey b L Q e = Σ_{a < Q} rowCode b L a e · (b ^ L) ^ a` is the number whose digits at the radix
  `b ^ L` are the row codes.

So the order of `orderKey` compares the code of the last row first, and the order of `rowCode`
compares the digit of the highest column first.

Proved, for arbitrary terms in an arbitrary context, at a positive radix:

* `row_code_lt`: `rowCode b L u e < b ^ L`; `order_key_lt`: `orderKey b L Q e < (b ^ L) ^ Q`;
* for a legitimate move `x ↦ x + δ_a` from the label `pairT a k` to the label `pairT a (k + 1)`, with
  `k + 1 < L`: `row_code_raised`, `rowCode (x + δ_a) + b ^ k = rowCode x + b ^ (k + 1)` for the row `a`,
  `row_code_other`, the code of every other row is unchanged, and `order_key_raised`,
  `orderKey (x + δ_a) + b ^ k · (b ^ L) ^ a = orderKey x + b ^ (k + 1) · (b ^ L) ^ a`;
* `sameAbove b L Q u d e`: the digits of `d` and `e` in the rows `a` with `u < a < Q` and the columns
  below `L` are equal. Then `orderKey Q d + orderKey (u + 1) e = orderKey Q e + orderKey (u + 1) d`
  (`order_key_tail`);
* `row_code_le_of_key`: if moreover `orderKey Q d ≤ orderKey Q e`, then `rowCode u d ≤ rowCode u e`;
* `key_above_of_move`: if `d` and `e` agree above the row `u`, a legitimate move of a row `a > u` at
  `d` gives a degree whose key is above the key of `e`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueRowCode

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionSemiEuler (digit_congr)
open SourceCoefficientReductionSemiLowAddress (agreeExcept sum_single_change)
open SourceCoefficientReductionUniqueDigitMoves
open SourceCoefficientReductionUniqueMoveCells (shiftOf label_ne)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The code of one row -/

/-- The summand of the column `k` of the row code. -/
def rowTerm (b u e k : PTm n) : PTm n := dg b (pairT u k) e * pw b k

ipra_subst rowTerm [PTm.subst_mul, dg, pw, subst_ap2, subst_pairT]

/-- The data of the row code. -/
def rowData (b u e : PTm n) : PTm n := pairT b (pairT u e)

ipra_subst rowData [subst_pairT]

/-- The summand program of the row code. -/
def rowBody : PTm 2 := rowTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem row_body_at (b u e k : PTm n) : Γ ⊢[PRAAx] inst2 rowBody k (rowData b u e) ≐ rowTerm b u e k := by
  simp only [rowBody, rowData, inst2, subst_rowTerm, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have t := snd_pair (Γ := Γ) b (pairT u e)
  ipra_congr (rowTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair b (pairT u e), t.fstE, t.sndE, .eqRefl k] using [subst_rowTerm]

/-- The code of the digits of the row `u` of the monomial of degree `e` in the columns below `L`. -/
def rowCode (b L u e : PTm n) : PTm n := ap2 (sumF rowBody) L (rowData b u e)

ipra_subst rowCode [subst_ap2, subst_rowData]

theorem row_code_congr (b L u : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] rowCode b L u e ≐ rowCode b L u e' := by
  ipra_congr (rowCode (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl b, .eqRefl L, .eqRefl u, h]
    using [subst_rowCode]

theorem row_code_zero (b u e : PTm n) : Γ ⊢[PRAAx] rowCode b zero u e ≐ zero := sum_zero _ _

theorem row_code_succ (b L u e : PTm n) :
    Γ ⊢[PRAAx] rowCode b (succ L) u e ≐ rowCode b L u e + dg b (pairT u L) e * pw b L :=
  (sum_succ' rowBody L (rowData b u e)).eqTrans (congrAdd (.eqRefl _) (row_body_at b u e L))

/-- The code of a row is below `b ^ L`. -/
theorem row_code_lt (b L u e : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] lt (rowCode b L u e) (pw b L) := by
  ipra_qfind_at L with (lt (rowCode (Syn.shift b) (var 0) (Syn.shift u) (Syn.shift e)) (pw (Syn.shift b) (var 0)))
    (lt_QF _ _) [subst_lt, subst_rowCode, pw, subst_ap2]
  · exact lt_congr (row_code_zero b u e).eqSymm (pw_zero b).eqSymm (le_refl one)
  · ipra_step [ih] with [hb] using [PTm.subst_pred, ConciseIPRA.PTm.subst_succ]
    exact lt_congr ((row_code_succ _ _ _ _).eqTrans (add_comm _ _)).eqSymm
      ((pw_succ _ _).eqTrans (mul_comm _ _)).eqSymm (Order.mul_add_lt_mul (digit_lt _ _ _ hb) ih)

/-! ## The digits after adding or removing one power -/

private theorem added_other (b l x j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] lt (succ (dg b l x)) b) (hj : Γ ⊢[PRAAx] neg (j ≐ l)) :
    Γ ⊢[PRAAx] dg b j (x + pw b l) ≐ dg b j x :=
  .orE (lt_or_le j l) (add_power_low b l x j hb.wk Prf.hyp0)
    (add_power_high b l x j hb.wk h.wk (Order.lt_of_le_of_ne Prf.hyp0 (Order.ne_symm hj.wk)))

private theorem removed_other (b l x j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] lt zero (dg b l x)) (hj : Γ ⊢[PRAAx] neg (j ≐ l)) :
    Γ ⊢[PRAAx] dg b j (monus x (pw b l)) ≐ dg b j x :=
  .orE (lt_or_le j l) (sub_power_low b l x j hb.wk (power_le_of_digit b l x hb h).wk Prf.hyp0)
    (sub_power_high b l x j hb.wk h.wk (Order.lt_of_le_of_ne Prf.hyp0 (Order.ne_symm hj.wk)))

/-- Two labels of one row are different if their columns are. -/
theorem column_ne (u j k : PTm n) (h : Γ ⊢[PRAAx] neg (j ≐ k)) : Γ ⊢[PRAAx] neg (pairT u j ≐ pairT u k) :=
  .impI (.impE h.wk (LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap.pair_second Prf.hyp0))

private theorem row_added (b L u k x : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hk : Γ ⊢[PRAAx] lt k L)
    (h : Γ ⊢[PRAAx] lt (succ (dg b (pairT u k) x)) b) :
    Γ ⊢[PRAAx] rowCode b L u (x + pw b (pairT u k)) ≐ rowCode b L u x + pw b k := by
  have agree : Γ ⊢[PRAAx] agreeExcept rowBody rowBody (rowData b u (x + pw b (pairT u k))) (rowData b u x) L k := by
    unfold agreeExcept
    ipra_enter [hj, hne] with [hb, h] using [subst_rowData, subst_lt, PTm.subst_add, dg, pw, subst_ap2, subst_pairT,
      PTm.subst_pred, ConciseIPRA.PTm.subst_succ]
    exact (row_body_at _ _ _ (var 0)).eqTrans
      ((congrMul (added_other _ _ _ _ hb h (column_ne _ _ _ hne)) (.eqRefl _)).eqTrans
        (row_body_at _ _ _ (var 0)).eqSymm)
  have change : Γ ⊢[PRAAx] rowCode b L u (x + pw b (pairT u k)) + inst2 rowBody k (rowData b u x) ≐
      rowCode b L u x + inst2 rowBody k (rowData b u (x + pw b (pairT u k))) :=
    sum_single_change _ _ _ _ _ _ hk agree
  have before := row_body_at (Γ := Γ) b u x k
  have after : Γ ⊢[PRAAx] inst2 rowBody k (rowData b u (x + pw b (pairT u k))) ≐
      succ (dg b (pairT u k) x) * pw b k :=
    (row_body_at b u _ k).eqTrans (congrMul (add_power_at b (pairT u k) x hb h) (.eqRefl _))
  unfold rowTerm at before
  refine add_right_cancel (c := dg b (pairT u k) x * pw b k) ?_
  ipra_lc natEq change + natEq after - natEq before

private theorem row_removed (b L u k x : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hk : Γ ⊢[PRAAx] lt k L)
    (h : Γ ⊢[PRAAx] lt zero (dg b (pairT u k) x)) :
    Γ ⊢[PRAAx] rowCode b L u (monus x (pw b (pairT u k))) + pw b k ≐ rowCode b L u x := by
  have agree : Γ ⊢[PRAAx] agreeExcept rowBody rowBody (rowData b u (monus x (pw b (pairT u k)))) (rowData b u x) L
      k := by
    unfold agreeExcept
    ipra_enter [hj, hne] with [hb, h] using [subst_rowData, subst_lt, PTm.subst_monus, dg, pw, subst_ap2,
      subst_pairT, PTm.subst_pred, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact (row_body_at _ _ _ (var 0)).eqTrans
      ((congrMul (removed_other _ _ _ _ hb h (column_ne _ _ _ hne)) (.eqRefl _)).eqTrans
        (row_body_at _ _ _ (var 0)).eqSymm)
  have change : Γ ⊢[PRAAx] rowCode b L u (monus x (pw b (pairT u k))) + inst2 rowBody k (rowData b u x) ≐
      rowCode b L u x + inst2 rowBody k (rowData b u (monus x (pw b (pairT u k)))) :=
    sum_single_change _ _ _ _ _ _ hk agree
  have before := (row_body_at (Γ := Γ) b u x k).eqTrans
    (congrMul (sub_power_at b (pairT u k) x hb h).eqSymm (.eqRefl (pw b k)))
  have after := row_body_at (Γ := Γ) b u (monus x (pw b (pairT u k))) k
  unfold rowTerm at after
  refine add_right_cancel (c := dg b (pairT u k) (monus x (pw b (pairT u k))) * pw b k) ?_
  ipra_lc natEq change + natEq after - natEq before

/-- A legitimate move from the column `k` to the column `k + 1` of the row `u` raises the code of the
row by `b ^ (k + 1) - b ^ k`. -/
theorem row_code_raised (b L u k x : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hk : Γ ⊢[PRAAx] lt (succ k) L)
    (hlo : Γ ⊢[PRAAx] lt zero (dg b (pairT u k) x)) (hhi : Γ ⊢[PRAAx] lt (succ (dg b (pairT u (succ k)) x)) b) :
    Γ ⊢[PRAAx] rowCode b L u (x + shiftOf b k u) + pw b k ≐ rowCode b L u x + pw b (succ k) := by
  have lifted : Γ ⊢[PRAAx] lt zero (dg b (pairT u k) (x + pw b (pairT u (succ k)))) :=
    lt_congr (.eqRefl _) (add_power_low b _ x _ hb (label_lt u k)).eqSymm hlo
  exact (congrAdd (row_code_congr b L u (plus_move_eq b (pairT u k) (pairT u (succ k)) x hb (label_lt u k)))
      (.eqRefl _)).eqTrans
    ((row_removed b L u k _ hb (le_trans (le_succ_self _) hk) lifted).eqTrans (row_added b L u (succ k) x hb hk hhi))

/-- A legitimate move of the row `a` leaves the code of every other row. -/
theorem row_code_other (b L u a k x : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hlo : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) x)) (hhi : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) x)) b)
    (hne : Γ ⊢[PRAAx] neg (u ≐ a)) :
    Γ ⊢[PRAAx] rowCode b L u (x + shiftOf b k a) ≐ rowCode b L u x := by
  unfold rowCode
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hb, hlo, hhi, hne] using [subst_rowData, subst_lt, subst_neg, PTm.subst_add, subst_moveShift,
    dg, pw, subst_ap2, subst_pairT, PTm.subst_pred, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact (row_body_at _ _ _ (var 0)).eqTrans
    ((congrMul (plus_move_other _ _ _ _ _ hb (label_lt _ _) hlo hhi (label_ne _ _ _ _ hne) (label_ne _ _ _ _ hne))
      (.eqRefl _)).eqTrans (row_body_at _ _ _ (var 0)).eqSymm)

/-! ## The key -/

/-- The data of the key. -/
def keyData (b L e : PTm n) : PTm n := pairT b (pairT L e)

ipra_subst keyData [subst_pairT]

/-- The summand of the row `a` of the key. -/
def keyTerm (b L e a : PTm n) : PTm n := rowCode b L a e * pw (pw b L) a

ipra_subst keyTerm [PTm.subst_mul, subst_rowCode, pw, subst_ap2]

/-- The summand program of the key. -/
def keyBody : PTm 2 := keyTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem key_body_at (b L e a : PTm n) : Γ ⊢[PRAAx] inst2 keyBody a (keyData b L e) ≐ keyTerm b L e a := by
  simp only [keyBody, keyData, inst2, subst_keyTerm, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have t := snd_pair (Γ := Γ) b (pairT L e)
  ipra_congr (keyTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair b (pairT L e), t.fstE, t.sndE, .eqRefl a] using [subst_keyTerm]

/-- The number whose digits at the radix `b ^ L` are the codes of the rows below `Q` of the monomial of
degree `e`. -/
def orderKey (b L Q e : PTm n) : PTm n := ap2 (sumF keyBody) Q (keyData b L e)

ipra_subst orderKey [subst_ap2, subst_keyData]

theorem order_key_congr (b L Q : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] orderKey b L Q e ≐ orderKey b L Q e' := by
  ipra_congr (orderKey (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl b, .eqRefl L, .eqRefl Q, h]
    using [subst_orderKey]

theorem order_key_zero (b L e : PTm n) : Γ ⊢[PRAAx] orderKey b L zero e ≐ zero := sum_zero _ _

theorem order_key_succ (b L Q e : PTm n) :
    Γ ⊢[PRAAx] orderKey b L (succ Q) e ≐ orderKey b L Q e + rowCode b L Q e * pw (pw b L) Q :=
  (sum_succ' keyBody Q (keyData b L e)).eqTrans (congrAdd (.eqRefl _) (key_body_at b L e Q))

/-- The key is below `(b ^ L) ^ Q`. -/
theorem order_key_lt (b L Q e : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] lt (orderKey b L Q e) (pw (pw b L) Q) := by
  ipra_qfind_at Q with (lt (orderKey (Syn.shift b) (Syn.shift L) (var 0) (Syn.shift e))
    (pw (pw (Syn.shift b) (Syn.shift L)) (var 0))) (lt_QF _ _) [subst_lt, subst_orderKey, pw, subst_ap2]
  · exact lt_congr (order_key_zero b L e).eqSymm (pw_zero _).eqSymm (le_refl one)
  · ipra_step [ih] with [hb] using [PTm.subst_pred, ConciseIPRA.PTm.subst_succ]
    exact lt_congr ((order_key_succ _ _ _ _).eqTrans (add_comm _ _)).eqSymm
      ((pw_succ _ _).eqTrans (mul_comm _ _)).eqSymm (Order.mul_add_lt_mul (row_code_lt _ _ _ _ hb) ih)

/-- A legitimate move from the column `k` to the column `k + 1` of the row `a < Q` raises the key by
`(b ^ (k + 1) - b ^ k) · (b ^ L) ^ a`. -/
theorem order_key_raised (b L Q a k x : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (ha : Γ ⊢[PRAAx] lt a Q)
    (hk : Γ ⊢[PRAAx] lt (succ k) L) (hlo : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) x))
    (hhi : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) x)) b) :
    Γ ⊢[PRAAx] orderKey b L Q (x + shiftOf b k a) + pw b k * pw (pw b L) a ≐
      orderKey b L Q x + pw b (succ k) * pw (pw b L) a := by
  have agree : Γ ⊢[PRAAx] agreeExcept keyBody keyBody (keyData b L (x + shiftOf b k a)) (keyData b L x) Q a := by
    unfold agreeExcept
    ipra_enter [hj, hne] with [hb, hlo, hhi] using [subst_keyData, subst_lt, PTm.subst_add, subst_moveShift,
      dg, pw, subst_ap2, subst_pairT, PTm.subst_pred, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact (key_body_at _ _ _ (var 0)).eqTrans
      ((congrMul (row_code_other _ _ (var 0) _ _ _ hb hlo hhi hne) (.eqRefl _)).eqTrans
        (key_body_at _ _ _ (var 0)).eqSymm)
  have change : Γ ⊢[PRAAx] orderKey b L Q (x + shiftOf b k a) + inst2 keyBody a (keyData b L x) ≐
      orderKey b L Q x + inst2 keyBody a (keyData b L (x + shiftOf b k a)) :=
    sum_single_change _ _ _ _ _ _ ha agree
  have before := key_body_at (Γ := Γ) b L x a
  have after := key_body_at (Γ := Γ) b L (x + shiftOf b k a) a
  have row := congrMul (row_code_raised b L a k x hb hk hlo hhi) (.eqRefl (pw (pw b L) a))
  unfold keyTerm at before after
  refine add_right_cancel (c := rowCode b L a x * pw (pw b L) a) ?_
  ipra_lc natEq change + natEq after - natEq before + natEq row

/-! ## Degrees with the same rows above `u` -/

/-- The digits of `d` and of `e` in the row `a` and the columns below `L` are equal. -/
def sameRow (b L a d e : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶
    dg (Syn.shift b) (pairT (Syn.shift a) (var 0)) (Syn.shift d) ≐
      dg (Syn.shift b) (pairT (Syn.shift a) (var 0)) (Syn.shift e))

ipra_subst sameRow [subst_up_shift', subst_lt, dg, pw, subst_ap2, subst_pairT]

theorem same_row_at (b L a d e k : PTm n) (h : Γ ⊢[PRAAx] sameRow b L a d e) (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] dg b (pairT a k) d ≐ dg b (pairT a k) e := by
  ipra_elim h at k with [hk] using [sameRow, dg, pw, subst_ap2, subst_pairT]

/-- The digits of `d` and of `e` in the rows `a` with `u < a < Q` and the columns below `L` are
equal. -/
def sameAbove (b L Q u d e : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶ (lt (Syn.shift u) (var 0) ⟶
    sameRow (Syn.shift b) (Syn.shift L) (var 0) (Syn.shift d) (Syn.shift e)))

ipra_subst sameAbove [subst_up_shift', subst_lt, subst_sameRow]

theorem same_above_at (b L Q u d e a : PTm n) (h : Γ ⊢[PRAAx] sameAbove b L Q u d e) (ha : Γ ⊢[PRAAx] lt a Q)
    (hu : Γ ⊢[PRAAx] lt u a) : Γ ⊢[PRAAx] sameRow b L a d e := by
  ipra_elim h at a with [ha, hu] using [sameAbove, subst_sameRow]

/-- Rows with the same digits have the same code. -/
theorem row_code_same (b L a d e : PTm n) (h : Γ ⊢[PRAAx] sameRow b L a d e) :
    Γ ⊢[PRAAx] rowCode b L a d ≐ rowCode b L a e := by
  unfold rowCode
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h] using [subst_sameRow, subst_rowData]
  exact (row_body_at _ _ _ (var 0)).eqTrans
    ((congrMul (same_row_at _ _ _ _ _ (var 0) h hk) (.eqRefl _)).eqTrans (row_body_at _ _ _ (var 0)).eqSymm)

/-- The summands of `f` with the data `x` and `y` agree at the indices `i` with `J ≤ i < Q`. -/
def tailAgree (f : PTm 2) (x y Q J : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶ (le (Syn.shift J) (var 0) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ inst2 f (var 0) (Syn.shift y)))

ipra_subst tailAgree [subst_up_shift', subst_lt, subst_le, subst_inst2]

theorem tail_agree_at (f : PTm 2) (x y Q J i : PTm n) (h : Γ ⊢[PRAAx] tailAgree f x y Q J)
    (hi : Γ ⊢[PRAAx] lt i Q) (hJ : Γ ⊢[PRAAx] le J i) : Γ ⊢[PRAAx] inst2 f i x ≐ inst2 f i y := by
  ipra_elim h at i with [hi, hJ] using [tailAgree, subst_inst2]

private theorem tail_index (Q J i : PTm n) (hJ : Γ ⊢[PRAAx] le J Q) (hi : Γ ⊢[PRAAx] lt i (monus Q J)) :
    Γ ⊢[PRAAx] lt (J + i) Q :=
  le_congr (add_succ _ _) (eq_add_of_le hJ).eqSymm (add_le_add_left J hi)

/-- Two bounded sums whose summands agree from the index `J` on differ by their prefixes. -/
theorem sum_same_tail (f : PTm 2) (x y Q J : PTm n) (hJ : Γ ⊢[PRAAx] le J Q)
    (h : Γ ⊢[PRAAx] tailAgree f x y Q J) :
    Γ ⊢[PRAAx] ap2 (sumF f) Q x + ap2 (sumF f) J y ≐ ap2 (sumF f) Q y + ap2 (sumF f) J x := by
  have split (z : PTm n) : Γ ⊢[PRAAx] ap2 (sumF f) Q z ≐
      ap2 (sumF f) J z + ap2 (sumF (offB f)) (monus Q J) (pairT J z) :=
    (congrAp2 (sumF f) (eq_add_of_le hJ) (.eqRefl z)).eqTrans (sum_split f J (monus Q J) z)
  have tails : Γ ⊢[PRAAx] ap2 (sumF (offB f)) (monus Q J) (pairT J x) ≐
      ap2 (sumF (offB f)) (monus Q J) (pairT J y) := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] with [hJ, h] using [subst_tailAgree, subst_le, subst_pairT, PTm.subst_monus]
    exact (inst2_offB_pair f (var 0) _ _).eqTrans
      ((tail_agree_at f _ _ _ _ _ h (tail_index _ _ (var 0) hJ hi) (le_add_right _ _)).eqTrans
        (inst2_offB_pair f (var 0) _ _).eqSymm)
  have sx := split x
  have sy := split y
  ipra_lc natEq sx - natEq sy + natEq tails

/-- If `d` and `e` agree in the rows above `u`, their keys differ by the keys of the rows up to
`u`. -/
theorem order_key_tail (b L Q u d e : PTm n) (hu : Γ ⊢[PRAAx] lt u Q) (h : Γ ⊢[PRAAx] sameAbove b L Q u d e) :
    Γ ⊢[PRAAx] orderKey b L Q d + orderKey b L (succ u) e ≐ orderKey b L Q e + orderKey b L (succ u) d := by
  refine sum_same_tail keyBody _ _ Q (succ u) hu ?_
  unfold tailAgree
  ipra_enter [ha, hua] with [h] using [subst_sameAbove, subst_keyData, ConciseIPRA.PTm.subst_succ]
  exact (key_body_at _ _ _ (var 0)).eqTrans
    ((congrMul (row_code_same _ _ _ _ _ (same_above_at _ _ _ _ _ _ (var 0) h ha hua)) (.eqRefl _)).eqTrans
      (key_body_at _ _ _ (var 0)).eqSymm)

/-- If `d` and `e` agree in the rows above `u` and the key of `d` is at most the key of `e`, the code of
the row `u` of `d` is at most the code of the row `u` of `e`. -/
theorem row_code_le_of_key (b L Q u d e : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hu : Γ ⊢[PRAAx] lt u Q)
    (h : Γ ⊢[PRAAx] sameAbove b L Q u d e) (key : Γ ⊢[PRAAx] le (orderKey b L Q d) (orderKey b L Q e)) :
    Γ ⊢[PRAAx] le (rowCode b L u d) (rowCode b L u e) := by
  have tail := order_key_tail b L Q u d e hu h
  have low : Γ ⊢[PRAAx] le (orderKey b L (succ u) d) (orderKey b L (succ u) e) := by
    refine le_of_add_le_add_right (c := orderKey b L Q e) ?_
    refine le_congr ((add_comm _ _).eqTrans tail.eqSymm).eqSymm (add_comm _ _) (add_le_add_right _ key)
  refine .orE (lt_or_le (rowCode b L u e) (rowCode b L u d)) ?_ Prf.hyp0
  have above : lt (rowCode b L u e) (rowCode b L u d) :: Γ ⊢[PRAAx]
      lt (orderKey b L (succ u) e) (rowCode b L u d * pw (pw b L) u) :=
    lt_congr ((add_comm _ _).eqTrans (order_key_succ b L u e).eqSymm) (.eqRefl _)
      (Order.mul_add_lt_mul Prf.hyp0 (order_key_lt b L u e hb.wk))
  have below : Γ ⊢[PRAAx] le (rowCode b L u d * pw (pw b L) u) (orderKey b L (succ u) d) :=
    le_congr (.eqRefl _) (order_key_succ b L u d).eqSymm (le_add_left _ _)
  exact lt_irrefl _ _ (lt_of_lt_of_le above (le_trans below.wk low.wk))

/-- If `d` and `e` agree in the rows above `u`, a legitimate move of a row `a > u` at `d` gives a degree
whose key is above the key of `e`. -/
theorem key_above_of_move (b L Q u d e a k : PTm n) (hb : Γ ⊢[PRAAx] le two b) (ha : Γ ⊢[PRAAx] lt a Q)
    (hua : Γ ⊢[PRAAx] lt u a) (hk : Γ ⊢[PRAAx] lt (succ k) L) (h : Γ ⊢[PRAAx] sameAbove b L Q u d e)
    (hlo : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d)) (hhi : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) d)) b) :
    Γ ⊢[PRAAx] lt (orderKey b L Q e) (orderKey b L Q (d + shiftOf b k a)) := by
  have hb1 : Γ ⊢[PRAAx] b ≐ succ (pred b) := Common.pos_of_two_le hb
  have tail := order_key_tail b L Q u d e (lt_of_lt_of_le hua (le_of_lt ha)) h
  have raised := order_key_raised b L Q a k d hb1 ha hk hlo hhi
  have small : Γ ⊢[PRAAx] lt (orderKey b L (succ u) e) (pw (pw b L) a) :=
    lt_of_lt_of_le (order_key_lt b L (succ u) e hb1)
      (pw_le_pw_exp (Common.one_le_of_pos (Common.pos_pw hb1 L)) hua)
  have step : Γ ⊢[PRAAx] le (succ (pw b k)) (pw b (succ k)) := by
    have one_le : Γ ⊢[PRAAx] le one (pw b k) := Common.one_le_of_pos (Common.pos_pw hb1 k)
    have double := mul_le_mul_left (pw b k) hb
    refine le_trans ?_ (le_congr (.eqRefl _) (pw_succ b k).eqSymm double)
    exact le_congr (succ_eq_add_one _).eqSymm (by ipra_ring) (add_le_add_left (pw b k) one_le)
  have gain := mul_le_mul_right (pw (pw b L) a) step
  ipra_le! with [raised, tail, small, gain]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueRowCode
