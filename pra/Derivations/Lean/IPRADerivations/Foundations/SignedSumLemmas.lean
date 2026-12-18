import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Foundations.NaturalGram
import IPRADerivations.Core.SumSplit

/-! # Cut-point splitting, single-point collapse, scalar factoring, and row/column evaluation for signed sums

General combinators on `ZB` and `ZB3` complementing `Foundations.SignedSums`:

* `ZT.eq_of_parts`, `zt_cancel_pos`: componentwise equality and cancellation of a
  positive natural factor in `ZT.eq`;
* `ZB.toZ_sum_bound_congr`, `ZB.toZ_sum_split`: bound congruence and cut-point splitting;
* `ZB.toZ_sum_zero_of_all`, `ZB.toZ_sum_point`: vanishing sums and collapse of a sum
  whose terms vanish away from a single index `j < N`;
* `ZB.toZ_sum_scale`: pulling an index-independent signed factor `K : ZT n` out of a
  bounded signed sum;
* `ZB3.rows_toZ`, `ZB3.cols_toZ`, `ZB3.rowBody_toZ`, `ZB3.colBody_toZ`: connecting `ZB3.rows`
  and `ZB3.cols` to inner `ZB.sum` evaluations for signed Fubini arguments. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (mul_cancel)
open LeanProofs.IPRA.Foundations.NaturalGram (row_at col_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ZT

theorem eq_of_parts {u v : ZT n}
    (hp : Γ ⊢[PRAAx] u.pos ≐ v.pos) (hn : Γ ⊢[PRAAx] u.neg ≐ v.neg) :
    Γ ⊢[PRAAx] ZT.eq u v :=
  congrAdd hp hn.eqSymm

/-- Cancel a positive natural multiplier `K` from a signed integer equation `K · X = K · Y`. -/
theorem cancel_pos {K : PTm n} {X Y : ZT n}
    (hk : Γ ⊢[PRAAx] K ≐ succ (pred K))
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat K * X) (ZT.ofNat K * Y)) :
    Γ ⊢[PRAAx] ZT.eq X Y := by
  have h' : Γ ⊢[PRAAx]
      (K * X.pos + zero * X.neg) + (K * Y.neg + zero * Y.pos) ≐
        (K * Y.pos + zero * Y.neg) + (K * X.neg + zero * X.pos) := h
  refine mul_cancel hk ?_
  ipra_lc natEq h'

end ZT

namespace ZB

/-- Offset signed body `(i, ⟨M, x⟩) ↦ b(M + i, x)`. -/
def offZB (b : ZB) : ZB := ⟨offB b.pos, offB b.neg⟩

theorem offZB_val (b : ZB) (i M x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((offZB b).val i (pairT M x)) (b.val (M + i) x) :=
  ZT.eq_of_parts (inst2_offB_pair b.pos i M x) (inst2_offB_pair b.neg i M x)

theorem toZ_sum_bound_congr (b : ZB) {N₁ N₂ : PTm n}
    (hN : Γ ⊢[PRAAx] N₁ ≐ N₂) (x : PTm n) :
    ZT.toZ Γ (b.sum N₁ x) = ZT.toZ Γ (b.sum N₂ x) := by
  have hp := natEq (congrAp2 (sumF b.pos) hN (.eqRefl x))
  have hn := natEq (congrAp2 (sumF b.neg) hN (.eqRefl x))
  rw [toZ_sum, toZ_sum]
  linear_combination hp - hn

theorem toZ_sum_split (b : ZB) (M K x : PTm n) :
    ZT.toZ Γ (b.sum (M + K) x) =
      ZT.toZ Γ (b.sum M x) + ZT.toZ Γ ((offZB b).sum K (pairT M x)) := by
  have hp := natEq (sum_split (Γ := Γ) b.pos M K x)
  have hn := natEq (sum_split (Γ := Γ) b.neg M K x)
  simp only [Q.mk_add, map_add] at hp hn
  rw [toZ_sum, toZ_sum, toZ_sum]
  dsimp only [offZB]
  linear_combination hp - hn

theorem toZ_sum_zero_of_all (b : ZB) (N x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (b.val (var 0) (Syn.shift x)) (ZT.ofNat zero))) :
    ZT.toZ Γ (b.sum N x) = 0 := by
  refine (toZ_sum_congr b (0 : ZB) x zero N ?_).trans (toZ_sum_zeroB N zero)
  ipra_enter [hi] using [ZB.subst_val]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let Δ := lt (var 0) (S N) :: Γ.map Fm.shift
  have z0 : (0 : ZB).val (var 0 : PTm (n + 1)) zero = ZT.ofNat zero := by
    change ZT.mk (inst2 (zero : PTm 2) (var 0) zero) (inst2 (zero : PTm 2) (var 0) zero) = ZT.mk zero zero
    simp only [inst2, PTm.subst_zero]
  rw [z0]
  have ho : Δ ⊢[PRAAx] lt (var 0) (S N) ⟶ ZT.eq (b.val (var 0) (S x)) (ZT.ofNat zero) := by
    simpa [S, Syn.shift, ZB.subst_val] using h.allOpen.wk
  exact ho.impE hi

/-- If `b(i, x) = 0` for all `i < N` with `i ≠ j`, and `j < N`, then `∑_{i < N} b(i, x) = b(j, x)`. -/
theorem toZ_sum_point (b : ZB) {j N x : PTm n}
    (hj : Γ ⊢[PRAAx] lt j N)
    (hzero : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      LeanProofs.IPRA.neg (var 0 ≐ Syn.shift j) ⟶
      ZT.eq (b.val (var 0) (Syn.shift x)) (ZT.ofNat zero))) :
    ZT.toZ Γ (b.sum N x) = ZT.toZ Γ (b.val j x) := by
  have hN : Γ ⊢[PRAAx] N ≐ succ j + monus N (succ j) := eq_add_of_le hj
  rw [toZ_sum_bound_congr b hN x, toZ_sum_split b (succ j) (monus N (succ j)) x, toZ_sum_succ b j x]
  have hpre : ZT.toZ Γ (b.sum j x) = 0 := by
    refine toZ_sum_zero_of_all b j x ?_
    ipra_enter [hi] with [hj] using [ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S j) :: Γ.map Fm.shift
    have hiN : Δ ⊢[PRAAx] lt (var 0) (S N) := le_trans hi (le_of_lt hj)
    have hne : Δ ⊢[PRAAx] LeanProofs.IPRA.neg (var 0 ≐ S j) :=
      .impI (lt_irrefl (S j) _ (lt_congr Prf.hyp0 (.eqRefl (S j)) hi.wk))
    have hall : Δ ⊢[PRAAx] lt (var 0) (S N) ⟶ LeanProofs.IPRA.neg (var 0 ≐ S j) ⟶
        ZT.eq (b.val (var 0) (S x)) (ZT.ofNat zero) := by
      simpa [S, Syn.shift, ZB.subst_val] using hzero.allOpen.wk
    exact (hall.impE hiN).impE hne
  have hsuf : ZT.toZ Γ ((offZB b).sum (monus N (succ j)) (pairT (succ j) x)) = 0 := by
    refine toZ_sum_zero_of_all (offZB b) (monus N (succ j)) (pairT (succ j) x) ?_
    ipra_enter [hk] with [hN] using [ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let k : PTm (n + 1) := var 0
    let Δ := lt k (monus (S N) (S j).succ) :: Γ.map Fm.shift
    have hkN : Δ ⊢[PRAAx] lt ((S j).succ + k) (S N) :=
      le_of_eq_add (d := monus (monus (S N) (S j).succ) k.succ)
        (by ipra_lc natEq hN + natEq (eq_add_of_le hk) + natEq (add_succ (S j).succ k))
    have hne : Δ ⊢[PRAAx] LeanProofs.IPRA.neg ((S j).succ + k ≐ S j) := by
      refine .impI ?_
      have hgt : (((S j).succ + k ≐ S j) :: Δ) ⊢[PRAAx] lt (S j) ((S j).succ + k) :=
        le_of_eq_add (d := k) (.eqRefl _)
      exact lt_irrefl (S j) _ (lt_congr (.eqRefl (S j)) Prf.hyp0 hgt)
    have hinst : Δ ⊢[PRAAx] ZT.eq (b.val ((S j).succ + k) (S x)) (ZT.ofNat zero) := by
      have h2 : Δ ⊢[PRAAx] lt ((S j).succ + k) (S N) ⟶ LeanProofs.IPRA.neg ((S j).succ + k ≐ S j) ⟶
          ZT.eq (b.val ((S j).succ + k) (S x)) (ZT.ofNat zero) := by
        simpa [S, Fm.shift, Syn.shift, Syn.up, Syn.inst, Syn.subst_subst, ZB.subst_val] using
          (Prf.allE ((S j).succ + k) hzero.shift).wk
      exact (h2.impE hkN).impE hne
    exact ZT.derive ((ZT.toZ_eq (offZB_val b k (S j).succ (S x))).trans (ZT.toZ_eq hinst))
  rw [hpre, hsuf]
  ring

/-- Signed body `(i, ⟨⟨kp, kn⟩, y⟩) ↦ ⟨kp, kn⟩ · c(i, y)`. -/
def scaleZB (c : ZB) : ZB :=
  ⟨addBody (fstT (fstT (var 1)) * sndB c.pos) (sndT (fstT (var 1)) * sndB c.neg),
   addBody (fstT (fstT (var 1)) * sndB c.neg) (sndT (fstT (var 1)) * sndB c.pos)⟩

private theorem scale_part (f : PTm 2) (a b N y : PTm n) (first : Bool) :
    let coeff : PTm 2 := if first then fstT (fstT (var 1)) else sndT (fstT (var 1))
    Γ ⊢[PRAAx] ap2 (sumF (coeff * sndB f)) N (pairT (pairT a b) y) ≐
      (if first then a else b) * ap2 (sumF f) N y := by
  intro coeff
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_hi]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let i : PTm (n + 1) := var 0
  let Δ := lt i (S N) :: Γ.map Fm.shift
  let z := pairT (pairT (S a) (S b)) (S y)
  have e_mul : inst2 (coeff * sndB f) i z = inst2 coeff i z * inst2 (sndB f) i z := by
    simp [inst2]
  rw [e_mul, inst2_sndB]
  have hy : Δ ⊢[PRAAx] sndT z ≐ S y := snd_pair (pairT (S a) (S b)) (S y)
  cases first
  · simp only [coeff, Bool.false_eq_true, if_false]
    have hb_eq : Δ ⊢[PRAAx] inst2 (sndT (fstT (var 1))) i z ≐ S b := by
      dsimp only [inst2]
      simp only [subst_sndT, subst_fstT, Syn.subst_var, Matrix.cons_val_one]
      exact (congrSnd (fst_pair (pairT (S a) (S b)) (S y))).eqTrans (snd_pair (S a) (S b))
    exact congrMul hb_eq (congrInst2 f (.eqRefl i) hy)
  · simp only [coeff, if_true]
    have ha_eq : Δ ⊢[PRAAx] inst2 (fstT (fstT (var 1))) i z ≐ S a := by
      dsimp only [inst2]
      simp only [subst_fstT, Syn.subst_var, Matrix.cons_val_one]
      exact (congrFst (fst_pair (pairT (S a) (S b)) (S y))).eqTrans (fst_pair (S a) (S b))
    exact congrMul ha_eq (congrInst2 f (.eqRefl i) hy)

theorem toZ_sum_scaleZB (c : ZB) (K : ZT n) (N y : PTm n) :
    ZT.toZ Γ ((scaleZB c).sum N (pairT (pairT K.pos K.neg) y)) =
      ZT.toZ Γ K * ZT.toZ Γ (c.sum N y) := by
  let z := pairT (pairT K.pos K.neg) y
  have hp := natEq ((sum_add (Γ := Γ) _ _ N z).eqTrans
    (congrAdd (scale_part c.pos K.pos K.neg N y true) (scale_part c.neg K.pos K.neg N y false)))
  have hn := natEq ((sum_add (Γ := Γ) _ _ N z).eqTrans
    (congrAdd (scale_part c.neg K.pos K.neg N y true) (scale_part c.pos K.pos K.neg N y false)))
  simp only [if_true, Bool.false_eq_true, if_false, Q.mk_add, Q.mk_mul, map_add, map_mul] at hp hn
  rw [toZ_sum, toZ_sum, ZT.toZ]
  dsimp only [scaleZB]
  linear_combination hp - hn

/-- Factor an index-independent signed multiplier `K` out of a bounded signed sum. -/
theorem toZ_sum_scale (b c : ZB) (K : ZT n) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (b.val (var 0) (Syn.shift x))
        (K.subst (fun i => var i.succ) * c.val (var 0) (Syn.shift y)))) :
    ZT.toZ Γ (b.sum N x) = ZT.toZ Γ K * ZT.toZ Γ (c.sum N y) := by
  refine (toZ_sum_congr b (scaleZB c) x (pairT (pairT K.pos K.neg) y) N ?_).trans
    (toZ_sum_scaleZB c K N y)
  ipra_enter [hi] using [ZB.subst_val]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let i : PTm (n + 1) := var 0
  let Δ := lt i (S N) :: Γ.map Fm.shift
  let z := pairT (pairT (S K.pos) (S K.neg)) (S y)
  have h1 : Δ ⊢[PRAAx] ZT.eq (b.val i (S x)) (K.subst (fun j => var j.succ) * c.val i (S y)) := by
    have ho : Δ ⊢[PRAAx] lt i (S N) ⟶
        ZT.eq (b.val i (S x)) (K.subst (fun j => var j.succ) * c.val i (S y)) := by
      simpa [S, i, Syn.shift, ZB.subst_val] using h.allOpen.wk
    exact ho.impE hi
  have ha : Δ ⊢[PRAAx] fstT (fstT z) ≐ S K.pos :=
    (congrFst (fst_pair (pairT (S K.pos) (S K.neg)) (S y))).eqTrans (fst_pair (S K.pos) (S K.neg))
  have hb : Δ ⊢[PRAAx] sndT (fstT z) ≐ S K.neg :=
    (congrSnd (fst_pair (pairT (S K.pos) (S K.neg)) (S y))).eqTrans (snd_pair (S K.pos) (S K.neg))
  have hy : Δ ⊢[PRAAx] sndT z ≐ S y := snd_pair (pairT (S K.pos) (S K.neg)) (S y)
  have h2 : Δ ⊢[PRAAx] ZT.eq (K.subst (fun j => var j.succ) * c.val i (S y)) ((scaleZB c).val i z) := by
    refine ZT.eq_of_parts ?_ ?_
    · change Δ ⊢[PRAAx] S K.pos * inst2 c.pos i (S y) + S K.neg * inst2 c.neg i (S y) ≐
          inst2 (addBody (fstT (fstT (var 1)) * sndB c.pos) (sndT (fstT (var 1)) * sndB c.neg)) i z
      rw [inst2_addBody]
      have em1 : inst2 (fstT (fstT (var 1)) * sndB c.pos) i z =
          inst2 (fstT (fstT (var 1))) i z * inst2 (sndB c.pos) i z := by simp [inst2]
      have em2 : inst2 (sndT (fstT (var 1)) * sndB c.neg) i z =
          inst2 (sndT (fstT (var 1))) i z * inst2 (sndB c.neg) i z := by simp [inst2]
      rw [em1, em2, inst2_sndB, inst2_sndB]
      have ea : inst2 (fstT (fstT (var 1))) i z = fstT (fstT z) := by
        simp [inst2]
      have eb : inst2 (sndT (fstT (var 1))) i z = sndT (fstT z) := by
        simp [inst2]
      rw [ea, eb]
      exact congrAdd (congrMul ha.eqSymm (congrInst2 c.pos (.eqRefl i) hy.eqSymm))
        (congrMul hb.eqSymm (congrInst2 c.neg (.eqRefl i) hy.eqSymm))
    · change Δ ⊢[PRAAx] S K.pos * inst2 c.neg i (S y) + S K.neg * inst2 c.pos i (S y) ≐
          inst2 (addBody (fstT (fstT (var 1)) * sndB c.neg) (sndT (fstT (var 1)) * sndB c.pos)) i z
      rw [inst2_addBody]
      have em1 : inst2 (fstT (fstT (var 1)) * sndB c.neg) i z =
          inst2 (fstT (fstT (var 1))) i z * inst2 (sndB c.neg) i z := by simp [inst2]
      have em2 : inst2 (sndT (fstT (var 1)) * sndB c.pos) i z =
          inst2 (sndT (fstT (var 1))) i z * inst2 (sndB c.pos) i z := by simp [inst2]
      rw [em1, em2, inst2_sndB, inst2_sndB]
      have ea : inst2 (fstT (fstT (var 1))) i z = fstT (fstT z) := by
        simp [inst2]
      have eb : inst2 (sndT (fstT (var 1))) i z = sndT (fstT z) := by
        simp [inst2]
      rw [ea, eb]
      exact congrAdd (congrMul ha.eqSymm (congrInst2 c.neg (.eqRefl i) hy.eqSymm))
        (congrMul hb.eqSymm (congrInst2 c.pos (.eqRefl i) hy.eqSymm))
  exact ZT.derive ((ZT.toZ_eq h1).trans (ZT.toZ_eq h2))

end ZB

namespace ZB3

/-- Direct evaluation of a two-index signed body `a(i, j, x)`. -/
def val (a : ZB3) (i j x : PTm n) : ZT n := ⟨inst3 a.pos i j x, inst3 a.neg i j x⟩

/-- Fixed-row signed body `(j, ⟨i, x⟩) ↦ a(i, j, x)`. -/
def rowBody (a : ZB3) : ZB := ⟨rowB a.pos, rowB a.neg⟩

/-- Fixed-column signed body `(i, ⟨j, x⟩) ↦ a(i, j, x)`. -/
def colBody (a : ZB3) : ZB := ⟨colB a.pos, colB a.neg⟩

theorem rowBody_val (a : ZB3) (i j x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (a.rowBody.val j (pairT i x)) (a.val i j x) :=
  ZT.eq_of_parts (row_at a.pos i j x) (row_at a.neg i j x)

theorem colBody_val (a : ZB3) (i j x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (a.colBody.val i (pairT j x)) (a.val i j x) :=
  ZT.eq_of_parts (col_at a.pos i j x) (col_at a.neg i j x)

theorem rows_val (a : ZB3) (i M x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (a.rows.val i (pairT M x)) (a.rowBody.sum M (pairT i x)) :=
  ZT.eq_of_parts (oB_at a.pos i M x) (oB_at a.neg i M x)

theorem cols_val (a : ZB3) (j N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (a.cols.val j (pairT N x)) (a.colBody.sum N (pairT j x)) :=
  ZT.eq_of_parts (pB_at a.pos j N x) (pB_at a.neg j N x)

end ZB3

#print axioms ZT.eq_of_parts
#print axioms ZT.cancel_pos
#print axioms ZB.offZB_val
#print axioms ZB.toZ_sum_bound_congr
#print axioms ZB.toZ_sum_split
#print axioms ZB.toZ_sum_zero_of_all
#print axioms ZB.toZ_sum_point
#print axioms ZB.toZ_sum_scaleZB
#print axioms ZB.toZ_sum_scale
#print axioms ZB3.rowBody_val
#print axioms ZB3.colBody_val
#print axioms ZB3.rows_val
#print axioms ZB3.cols_val

end LeanProofs.IPRA
