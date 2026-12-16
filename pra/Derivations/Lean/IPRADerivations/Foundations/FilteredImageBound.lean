import IPRADerivations.Foundations.FilteredInjection

/-! # Comparing the sizes of filtered lists by an injection between active rows -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K L key : PTm 2} {param : PTm 1} {N R x y i j : PTm n}

def mapsInto (K L key : PTm 2) (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    neg (inst2 L (inst2 key (var 0) (Syn.shift x)) (Syn.shift y) ≐ zero))

ipra_subst mapsInto [Syn.subst_shift,Syn.shift_subst]

theorem mapsInto_at (f : Γ ⊢[PRAAx] mapsInto K L key N x y)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 L (inst2 key i x) y ≐ zero) := by
  ipra_elim f at i with [hi,a] using [mapsInto,subst_inst2]

theorem eq_of_rank_eq (hi : Γ ⊢[PRAAx] lt i R) (a : Γ ⊢[PRAAx] neg (inst2 L i y ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j R) (b : Γ ⊢[PRAAx] neg (inst2 L j y ≐ zero))
    (e : Γ ⊢[PRAAx] rank L i y ≐ rank L j y) : Γ ⊢[PRAAx] i ≐ j :=
  (sel_rank L hi a).eqSymm.eqTrans
    ((FilteredEnumerationCode.sel_congr L e (.eqRefl R) (.eqRefl y)).eqTrans (sel_rank L hj b))

private def imageRank (L key : PTm 2) (param : PTm 1) : PTm 2 :=
  rank L key (inst1 param (var 1))

private theorem imageRank_at (L key : PTm 2) (param : PTm 1) (i x : PTm n) :
    inst2 (imageRank L key param) i x = rank L (inst2 key i x) (inst1 param x) := by
  simp only [imageRank,rank,inst2,subst_ap2,subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

/-- The target parameter can be extracted from the source parameter. The key
need only be injective on the source rows that pass the filter. -/
theorem rank_le_of_injection (p : Γ ⊢[PRAAx] inst1 param x ≐ y)
    (ran : Γ ⊢[PRAAx] boundedKeys K key N R x) (sep : Γ ⊢[PRAAx] distinctKeys K key N x)
    (f : Γ ⊢[PRAAx] mapsInto K L key N x y) :
    Γ ⊢[PRAAx] le (rank K N x) (rank L R y) := by
  refine rank_bound (key := imageRank L key param) ?_ ?_
  · unfold boundedKeys
    ipra_enter [hi,a] with [p,ran,f] using [subst_boundedKeys,subst_mapsInto]
    rw [imageRank_at]
    ipra_rw [p] using [rank]
    exact rank_lt_size L (key_lt ran hi a) (mapsInto_at f hi a)
  unfold distinctKeys
  ipra_enter [hi,a] with [p,ran,sep,f] using [subst_boundedKeys,subst_distinctKeys,subst_mapsInto]
  unfold distinctFrom
  ipra_enter [hj,b,e] with [p,ran,sep,f,hi,a] using [subst_boundedKeys,subst_distinctKeys,subst_mapsInto]
  refine key_injective sep hi a hj b (eq_of_rank_eq (key_lt ran hi a) (mapsInto_at f hi a)
    (key_lt ran hj b) (mapsInto_at f hj b) ?_)
  ipra_rw [← p] using [rank]
  simpa only [imageRank_at] using e

#print axioms rank_le_of_injection

end LeanProofs.IPRA.Foundations.FilteredEnumeration
