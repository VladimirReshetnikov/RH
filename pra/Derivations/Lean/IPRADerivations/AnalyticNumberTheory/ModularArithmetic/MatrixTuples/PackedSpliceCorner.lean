import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSpliceColumn

/-! # The constant coefficient under normalized splicing -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d t i a b B C : PTm n}

theorem basis_before_last (hp : Γ ⊢[PRAAx] le one p)
    (hb : Γ ⊢[PRAAx] lt b p) (hi : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] entry p N (basisColumn p N (pred N) b) i zero ≐ zero := by
  have hn := Common.pos_of_one_le (le_trans (Common.one_le_succ _) (le_of_lt hi))
  have k : Γ ⊢[PRAAx] lt i (pred N) := Order.le_of_lt_succ (lt_congr (.eqRefl _) hn hi)
  exact basisColumn_other hp hb (le_of_lt hi) (.impI ((Common.ne_of_lt k).wk.impE Prf.hyp0.eqSymm))

private theorem bottom_last (C : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] le one t)
    (ha : Γ ⊢[PRAAx] lt a p) (v : Γ ⊢[PRAAx] companion p t B)
    (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] entry p N (mul p N N one (splice p N d t C B) (spliceVector p d t a)) (d+i) zero ≐
      entry p N (basisColumn p N (pred N) (rem (corner p t B*a) p)) (d+i) zero := by
  have u := le_trans Common.one_le_two hp
  have k := bottom_index hn hi
  have hb : Γ ⊢[PRAAx] lt (rem (corner p t B*a) p) p := (div_mod_at (Common.pos_of_one_le u)).andE₂
  refine (splice_product_bottom _ _ hp hn hd ht ha hi).eqTrans ?_
  ipra_cases (lt_or_eq_of_le hi) as [s,last] with [u,hn,ht,hb,v,k]
  · have r := lt_congr (add_succ _ _) (.eqRefl _) (bottom_index hn s)
    exact (congrAp2 remF (mul_eq_zero_of_left (companion_zero v s)) (.eqRefl _)).eqTrans
      ((GRH.rem_zero_left u).eqTrans (basis_before_last u hb r).eqSymm)
  have r := succ_inj (last.eqTrans (Common.pos_of_one_le ht))
  have g := (add_succ d i).eqSymm.eqTrans ((congrAdd (.eqRefl _) last).eqTrans hn.eqSymm)
  have x := succ_inj (g.eqTrans (Common.pos_of_one_le (le_trans (Common.one_le_succ _) k)))
  ipra_rw [x,r] using [subst_entry]
  exact (basisColumn_self u hb (lt_congr x (.eqRefl _) k)).eqSymm

theorem splice_column (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] le one t)
    (ha : Γ ⊢[PRAAx] lt a p) (h : Γ ⊢[PRAAx] rem (corner p d C+a) p ≐ zero)
    (c : Γ ⊢[PRAAx] companion p d C) (v : Γ ⊢[PRAAx] companion p t B) :
    Γ ⊢[PRAAx] mul p N N one (splice p N d t C B) (spliceVector p d t a) ≐
      basisColumn p N (pred N) (rem (corner p t B*a) p) := by
  have u := le_trans Common.one_le_two hp
  refine ext u (mul_lt _ _ _ _ _ u) (basisColumn_lt _ _ _ u) ?_
  unfold agree sameColumn
  ipra_enter [hz,hi] with [hp,u,hn,hd,ht,ha,h,c,v] using
    [subst_entry,subst_mul,subst_splice,subst_spliceVector,subst_basisColumn,subst_corner,subst_companion]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  ipra_cases (lt_or_le (var 0) (Syn.shift (Syn.shift d))) as [top,bot] with [hp,u,hn,hd,ht,ha,h,c,v,hi]
  · have w := lt_of_le_of_lt top (lt_congr (IPRA.add_zero _) (.eqRefl _) (bottom_index hn ht))
    exact (splice_product_top _ hp hn hd ht ha h c top).eqTrans
      (basis_before_last u (div_mod_at (Common.pos_of_one_le u)).andE₂ w).eqSymm
  ipra_rw [eq_add_of_le bot] using [subst_entry]
  exact bottom_last _ hp hn hd ht ha v (offset_lt hn hi bot)

theorem splice_corner (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] le one t)
    (ha : Γ ⊢[PRAAx] lt a p) (h : Γ ⊢[PRAAx] rem (corner p d C+a) p ≐ zero)
    (c : Γ ⊢[PRAAx] companion p d C) (v : Γ ⊢[PRAAx] companion p t B) :
    Γ ⊢[PRAAx] corner p N (normalized p N (splice p N d t C B)) ≐ rem (corner p t B*a) p := by
  have u := le_trans Common.one_le_two hp
  exact normalized_corner hp (top_index hn hd) (vertical_lt _ _ _ u hn)
    ((vertical_top _ _ u hn hd (le_refl one)).eqTrans (basisColumn_self u hp hd))
    (div_mod_at (Common.pos_of_one_le u)).andE₂
    (splice_hessenberg hp hn (companion_hessenberg c) (companion_hessenberg v))
    (splice_column hp hn hd ht ha h c v)

#print axioms splice_corner

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
