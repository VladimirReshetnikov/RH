import IPRADerivations.Core.IntegerBounds
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SpecializeTactic

/-! # Signed sums of weakly decreasing sequences

For `j ≤ k ≤ m`, the sum over `[j,k)` lies between `(k-j) V[m-1]` and
`(k-j) V[j]`. Both bounds are zero on empty intervals, including `m = 0`.
Equality at the upper bound forces each entry in the interval to equal `V[j]`. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.SignedBlocks

open_ipra
open PolynomialBisection (zle_scale_cancel zle_antisym)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.ZB (subst_val subst_sum)

theorem subst_zle {k : ℕ} (σ : Fin n → PTm k) (u v : ZT n) :
    (zle u v).subst σ = zle (u.subst σ) (v.subst σ) :=
  ZT.subst_zle σ u v

def orderedAt (V : ZB) (m y j : PTm n) : Fm PTm n :=
  .all (le (Syn.shift j) (var 0) ⟶ lt (var 0) (Syn.shift m) ⟶
    zle (V.val (var 0) (Syn.shift y)) (V.val (Syn.shift j) (Syn.shift y)))

def sorted (V : ZB) (m y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ orderedAt V (Syn.shift m) (Syn.shift y) (var 0))

ipra_subst [orderedAt, sorted] [subst_zle, subst_val]

theorem compare (V : ZB) (m y j k : PTm n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] le j k)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] zle (V.val k y) (V.val j y) := by
  have hm := le_trans (Order.succ_le_succ hj) hk
  ipra_specialize ord at j as row with [hm] using [sorted,subst_orderedAt]
  ipra_specialize row at k as bound with [hj,hk] using [orderedAt,subst_zle,subst_val]
  exact bound

private def fromLeft (V : ZB) (y j k : PTm n) :=
  zle (V.sum k y - V.sum j y) (ZT.ofNat (monus k j) * V.val j y)

private def fromRight (V : ZB) (m y j k : PTm n) :=
  zle (ZT.ofNat (monus k j) * V.val (pred m) y) (V.sum k y - V.sum j y)

ipra_subst [fromLeft, fromRight] [subst_zle, subst_val, subst_sum]

private theorem empty_block (V : ZB) (m y j k : PTm n) (h : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] fromLeft V y j k ⋏ fromRight V m y j k := by
  ipra_rw [h] using [subst_fromLeft, subst_fromRight]
  unfold fromLeft fromRight
  refine .andI ?_ ?_ <;> refine zle_of_comb 0 ?_ (by znn) <;>
    ipra_close [natEq (monus_self (Γ := Γ) k)]

private theorem extend_block (V : ZB) (m y j k : PTm n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] le j k) (hk : Γ ⊢[PRAAx] lt k m)
    (ih : Γ ⊢[PRAAx] fromLeft V y j k ⋏ fromRight V m y j k) :
    Γ ⊢[PRAAx] fromLeft V y j (succ k) ⋏ fromRight V m y j (succ k) := by
  have hm := Common.pos_of_one_le (le_trans (Common.one_le_succ k) hk)
  have upper := compare V m y j k ord hj hk
  have lower := compare V m y k (pred m) ord (Common.le_pred_of_lt hk) (Common.pred_lt hm)
  have width := natEq (Common.monus_succ_of_le hj)
  unfold fromLeft fromRight at ih ⊢
  refine .andI ?_ ?_
  · ipra_zle [ZB.toZ_sum_succ] zsl ih.andE₁ + zsl upper with ZT.toZ Γ (V.val j y) * width
  · ipra_zle [ZB.toZ_sum_succ] zsl ih.andE₂ + zsl lower with -ZT.toZ Γ (V.val (pred m) y) * width

/-- Both bounds follow by advancing the same right endpoint. -/
theorem block_bounds (V : ZB) (m y j k : PTm n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] le j k)
    (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] zle (V.sum k y - V.sum j y) (ZT.ofNat (monus k j) * V.val j y) ⋏
      zle (ZT.ofNat (monus k j) * V.val (pred m) y) (V.sum k y - V.sum j y) := by
  suffices h : Γ ⊢[PRAAx] le j k ⟶ (fromLeft V y j k ⋏ fromRight V m y j k) from h.impE hj
  ipra_induct_upto k (⟨trivial, trivial, trivial⟩) using [subst_fromLeft, subst_fromRight]
  · exact .impI (empty_block V m y j zero (le_antisymm Prf.hyp0 (zero_le _)))
  · ipra_step [ih, hi] with [ord, hk] using [subst_fromLeft, subst_fromRight, subst_sorted]
    ipra_enter [hl]
    ipra_cases (lt_or_le (var 0) (Syn.shift j)) as [last, more] with [hl]
    · exact empty_block V _ _ _ _ (le_antisymm hl last)
    · exact extend_block V _ _ _ _ ord.wk2 more (le_trans hi hk).wk2 (ih.wk2.impE more)

theorem block (V : ZB) (m y j k : PTm n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] le j k)
    (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] zle (V.sum k y-V.sum j y) (ZT.ofNat (monus k j)*V.val j y) :=
  (block_bounds V m y j k ord hj hk).andE₁

theorem tail_minimum (V : ZB) (m y j k : PTm n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] le j k)
    (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (monus k j)*V.val (pred m) y) (V.sum k y-V.sum j y) :=
  (block_bounds V m y j k ord hj hk).andE₂

theorem plateau (V : ZB) (m y j k t : PTm n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] le j t)
    (ht : Γ ⊢[PRAAx] lt t k) (hk : Γ ⊢[PRAAx] le k m)
    (eq : Γ ⊢[PRAAx] ZT.eq (V.sum k y-V.sum j y) (ZT.ofNat (monus k j)*V.val j y)) :
    Γ ⊢[PRAAx] ZT.eq (V.val t y) (V.val j y) := by
  have left := block _ _ _ _ _ ord hj (le_trans (le_of_lt ht) hk)
  have right := block _ _ _ _ _ ord (le_of_lt ht) hk
  have hk' := le_trans hj (le_of_lt ht)
  have split : Γ ⊢[PRAAx] monus k j ≐ monus t j + monus k t := by
    ipra_lc natEq (eq_add_of_le (le_of_lt ht)) + natEq (eq_add_of_le hj) - natEq (eq_add_of_le hk')
  refine zle_antisym (compare _ _ _ _ _ ord hj (le_trans ht hk)) ?_
  apply zle_scale_cancel (Common.one_le_monus_of_lt _ _ ht)
  ipra_zle zsl left + zsl right with ZT.toZ_eq eq + ZT.toZ Γ (V.val j y)*natEq split

#print axioms block_bounds
#print axioms block
#print axioms tail_minimum
#print axioms plateau

end LeanProofs.IPRA.Analysis.SignedBlocks
