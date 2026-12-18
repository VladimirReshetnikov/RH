import IPRADerivations.Combinatorics.SignedReindex
import IPRADerivations.Foundations.SignedIncidence
import IPRADerivations.Core.IntCancel

/-! # Averaging a test against an invariant signed weight

Suppose B permutations of a finite interval preserve f and the sum of
the B translates of L equals B C at every point. Then the weighted
sum of L equals C times the sum of f. No group law or division is
needed. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.Combinatorics.PermutationAverage

open_ipra exports
open LeanProofs.IPRA.Foundations
open SignedIncidence (weighted weighted_at column rows row_at constant_columns)
open FiniteRetraction (embeds subst_embeds signed_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M B C x y u i j : PTm n}
variable {f : ZB} {L p q : PTm 2}

def moves (p q : PTm 2) (M B u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    embeds p q (Syn.shift M) (Syn.shift M) (pairT (var 0) (Syn.shift u)))

def preserves (f : ZB) (p : PTm 2) (M x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    ZT.eq (f.val (var 0) (Syn.shift x))
      (f.val (inst2 p (var 0) (Syn.shift z)) (Syn.shift x)))

def invariant (f : ZB) (p : PTm 2) (M B x u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    preserves f p (Syn.shift M) (Syn.shift x) (pairT (var 0) (Syn.shift u)))

def hits (L p : PTm 2) : PTm 3 :=
  inst2 L (inst2 p (var 0) (pairT (var 1) (sndT (var 2)))) (fstT (var 2))

def average (L p : PTm 2) (M B C y u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    ap2 (sumF (rowB (hits L p))) (Syn.shift B)
      (pairT (var 0) (pairT (Syn.shift y) (Syn.shift u))) ≐ Syn.shift B * Syn.shift C)

ipra_subst moves [Syn.shift_subst,Syn.subst_shift,subst_embeds]
ipra_subst preserves [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZB.subst_val,subst_inst2]
ipra_subst invariant [Syn.shift_subst,Syn.subst_shift,subst_preserves]
ipra_subst average [Syn.shift_subst,Syn.subst_shift]

theorem moves_at (h : Γ ⊢[PRAAx] moves p q M B u) (hj : Γ ⊢[PRAAx] lt j B) :
    Γ ⊢[PRAAx] embeds p q M M (pairT j u) := by
  unfold moves at h
  ipra_elim h at j with [hj] using [subst_embeds]

theorem invariant_at (h : Γ ⊢[PRAAx] invariant f p M B x u) (hj : Γ ⊢[PRAAx] lt j B) :
    Γ ⊢[PRAAx] preserves f p M x (pairT j u) := by
  unfold invariant at h
  ipra_elim h at j with [hj] using [subst_preserves]

theorem hits_at (L p : PTm 2) (i j y u : PTm n) :
    Γ ⊢[PRAAx] inst3 (hits L p) i j (pairT y u) ≐ inst2 L (inst2 p i (pairT j u)) y := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT y u] (hits L p) ≐ _
  simp only [hits,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2]

theorem hits_row (L p : PTm 2) (i j y u : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB (hits L p)) j (pairT i (pairT y u)) ≐
      inst2 L (inst2 p i (pairT j u)) y :=
  (NaturalGram.row_at _ _ _ _).eqTrans (hits_at _ _ _ _ _ _)

theorem permuted_column (L : PTm 2) (y : PTm n) (a : Γ ⊢[PRAAx] moves p q M B u)
    (b : Γ ⊢[PRAAx] invariant f p M B x u) (hj : Γ ⊢[PRAAx] lt j B) :
    Γ ⊢[PRAAx] ZT.eq (column f (hits L p) M j x (pairT y u))
      ((weighted f L).sum M (pairT x y)) := by
  have h := invariant_at b hj
  unfold preserves at h
  unfold column
  refine signed_sum (moves_at a hj) ?_
  ipra_enter [hi]
  apply ZT.derive
  have e := h.allOpen.wk.impE hi
  simp only [Syn.shift,subst_pairT] at e
  rw [weighted_at,weighted_at,ZT.toZ_eq e,ZT.toZ_ofNat,ZT.toZ_ofNat,
    natEq (NaturalGram.col_at _ _ _ _),natEq (hits_at _ _ _ _ _ _)]

theorem scaled_rows (f : ZB) (x : PTm n) (a : Γ ⊢[PRAAx] average L p M B C y u) :
    ZT.toZ Γ (rows f (hits L p) M B x (pairT y u)) =
      ZT.toZ Γ (ZT.ofNat (B*C)) * ZT.toZ Γ (f.sum M x) := by
  unfold rows
  refine SignedSumScale.sum_scale _ _ _ _ _ _ ?_
  unfold average at a
  ipra_enter [hi]
  apply ZT.derive
  rw [row_at,ZT.toZ_mul]
  have e := a.allOpen.wk.impE hi
  simp only [Syn.shift] at e
  simp only [ZT.toZ_ofNat,natEq e]
  ring

theorem weighted_sum (hb : Γ ⊢[PRAAx] le one B) (a : Γ ⊢[PRAAx] moves p q M B u)
    (b : Γ ⊢[PRAAx] invariant f p M B x u) (c : Γ ⊢[PRAAx] average L p M B C y u) :
    Γ ⊢[PRAAx] ZT.eq ((weighted f L).sum M (pairT x y)) (ZT.ofNat C * f.sum M x) := by
  have e : ZT.toZ Γ (rows f (hits L p) M B x (pairT y u)) =
      ZT.toZ Γ (ZT.ofNat B) * ZT.toZ Γ ((weighted f L).sum M (pairT x y)) := by
    refine constant_columns ?_
    ipra_enter [hj] with [a,b] using [subst_moves,subst_invariant,ZB.subst_sum]
    exact permuted_column _ _ a b hj
  apply zt_mul_eq_cancel_nat_left hb
  apply ZT.derive
  rw [ZT.toZ_mul,← e,scaled_rows f x c,ZT.toZ_mul,ZT.toZ_mul]
  simp only [ZT.toZ_ofNat,Q.mk_mul,map_mul,_root_.mul_assoc]

#print axioms weighted_sum

end LeanProofs.IPRA.Combinatorics.PermutationAverage
