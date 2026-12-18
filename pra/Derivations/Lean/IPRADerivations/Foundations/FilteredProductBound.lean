import IPRADerivations.Foundations.FilteredImageBound

/-! # A filtered injection into two filtered lists

Two projections may read different parameters. They only have
to separate elements on the retained part of the source. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra
open BoundedReflection (inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K L T A B : PTm 2} {N P Q x y z u v i j : PTm n}

def sends (K L A : PTm 2) (N P x y u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    let a := inst2 A (var 0) (Syn.shift u)
    lt a (Syn.shift P) ⋏ neg (inst2 L a (Syn.shift y) ≐ zero))

def separatesFrom (K A B : PTm 2) (N x u v i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    inst2 A (Syn.shift i) (Syn.shift u) ≐ inst2 A (var 0) (Syn.shift u) ⟶
    inst2 B (Syn.shift i) (Syn.shift v) ≐ inst2 B (var 0) (Syn.shift v) ⟶
    Syn.shift i ≐ var 0)

def separates (K A B : PTm 2) (N x u v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    separatesFrom K A B (Syn.shift N) (Syn.shift x) (Syn.shift u) (Syn.shift v) (var 0))

ipra_subst sends [Syn.shift_subst,Syn.subst_shift]
ipra_subst separatesFrom [Syn.shift_subst,Syn.subst_shift]
ipra_subst separates [Syn.shift_subst,Syn.subst_shift,subst_separatesFrom]

theorem sends_at (h : Γ ⊢[PRAAx] sends K L A N P x y u)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] lt (inst2 A i u) P ⋏ neg (inst2 L (inst2 A i u) y ≐ zero) := by
  ipra_elim h at i with [hi,a] using [sends,subst_inst2]

theorem separates_at (h : Γ ⊢[PRAAx] separates K A B N x u v)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (b : Γ ⊢[PRAAx] neg (inst2 K j x ≐ zero))
    (e : Γ ⊢[PRAAx] inst2 A i u ≐ inst2 A j u)
    (f : Γ ⊢[PRAAx] inst2 B i v ≐ inst2 B j v) : Γ ⊢[PRAAx] i ≐ j := by
  have step : Γ ⊢[PRAAx] separatesFrom K A B N x u v i := by
    ipra_elim h at i with [hi,a] using [separates,subst_separatesFrom,subst_inst2]
  ipra_elim step at j with [hj,b,e,f] using [separatesFrom,subst_inst2]

private def first (K : PTm 2) : PTm 2 := inst2 K (var 0) (fstT (var 1))

private theorem first_at (K : PTm 2) (i x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (first K) i (pairT x t) ≐ inst2 K i x := by
  ipra_eval [first]
  exact congrInst2 K (.eqRefl _) (fst_pair _ _)

private theorem first_rank (K : PTm 2) (N x t : PTm n) :
    Γ ⊢[PRAAx] rank (first K) N (pairT x t) ≐ rank K N x := by
  apply sum_congr_bounded
  ipra_enter [_hi] using [subst_pairT]
  rw [inst2_sgB,inst2_sgB]
  ipra_rw [first_at] using [Signum.sg]

private def code (L T A B : PTm 2) : PTm 2 :=
  let t := sndT (var 1)
  let a := fstT t
  let b := sndT t
  rank L (inst2 A (var 0) (fstT a)) (sndT a) * fstT b +
    rank T (inst2 B (var 0) (fstT (sndT b))) (sndT (sndT b))

private def aux (u v y z r : PTm n) := pairT (pairT u y) (pairT r (pairT v z))
ipra_subst aux

private theorem code_at (L T A B : PTm 2) (i x u v y z r : PTm n) :
    Γ ⊢[PRAAx] inst2 (code L T A B) i (pairT x (aux u v y z r)) ≐
      rank L (inst2 A i u) y*r + rank T (inst2 B i v) z := by
  ipra_eval [code,aux,rank,subst_ap2]
  refine congrAdd (congrMul (congrAp2 _ (congrInst2 A (.eqRefl _) ?_) (.eqRefl _)) (.eqRefl _))
    (congrAp2 _ (congrInst2 B (.eqRefl _) ?_) (.eqRefl _))
  all_goals unfold aux; ipra_pair_simp

private theorem split_eq {a b c d m : PTm n} (hb : Γ ⊢[PRAAx] lt b m)
    (hd : Γ ⊢[PRAAx] lt d m) (e : Γ ⊢[PRAAx] a*m+b ≐ c*m+d) :
    Γ ⊢[PRAAx] a ≐ c ⋏ b ≐ d := by
  have pos := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hb)
  have p := BlockSum.qr_block (i := a) pos hb
  have q := BlockSum.qr_block (i := c) pos hd
  exact .andI (p.andE₁.eqSymm.eqTrans ((congrAp2 quoF e (.eqRefl _)).eqTrans q.andE₁))
    (p.andE₂.eqSymm.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans q.andE₂))

theorem rank_le_product (l : Γ ⊢[PRAAx] sends K L A N P x y u)
    (r : Γ ⊢[PRAAx] sends K T B N Q x z v)
    (h : Γ ⊢[PRAAx] separates K A B N x u v) :
    Γ ⊢[PRAAx] le (rank K N x) (rank L P y*rank T Q z) := by
  refine le_congr (first_rank K N x (aux u v y z (rank T Q z))) (.eqRefl _)
    (rank_bound (key := code L T A B) ?_ ?_)
  · unfold boundedKeys
    ipra_enter [hi,a] with [l,r] using [subst_sends,subst_aux,subst_pairT,rank,subst_ap2]
    ipra_rw [first_at] at a
    ipra_rw [code_at] using [rank]
    have p := sends_at l hi a
    have q := sends_at r hi a
    exact Order.mul_add_lt_mul (rank_lt_size L p.andE₁ p.andE₂) (rank_lt_size T q.andE₁ q.andE₂)
  unfold distinctKeys distinctFrom
  ipra_enter [hi,a,hj,b,e] with [l,r,h] using
    [subst_sends,subst_separates,subst_aux,subst_pairT,rank,subst_ap2]
  ipra_rw [first_at] at a
  ipra_rw [first_at] at b
  ipra_rw* [code_at] at e using [rank]
  have p := sends_at l hi a
  have q := sends_at r hi a
  have s := sends_at l hj b
  have t := sends_at r hj b
  have eq := split_eq (rank_lt_size T q.andE₁ q.andE₂) (rank_lt_size T t.andE₁ t.andE₂) e
  exact separates_at h hi a hj b (eq_of_rank_eq p.andE₁ p.andE₂ s.andE₁ s.andE₂ eq.andE₁)
    (eq_of_rank_eq q.andE₁ q.andE₂ t.andE₁ t.andE₂ eq.andE₂)

#print axioms rank_le_product

end LeanProofs.IPRA.Foundations.FilteredEnumeration
