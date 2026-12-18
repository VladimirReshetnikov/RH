import IPRADerivations.Core.Fubini
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.BinderTactics

/-! # Dot products of bounded natural vectors and sums of columns

A common scale factor for all pairs of column dot products
persists when each family of columns is summed. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Foundations.NaturalGram

open_ipra
open LeanProofs.IPRA.PairedSum (fstB sndB inst2_fstB inst2_sndB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def terms (f g : PTm 2) := fstB f * sndB g

def dot (f g : PTm 2) (N x y : PTm n) := ap2 (sumF (terms f g)) N (pairT x y)

ipra_subst dot

theorem terms_at (f g : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (terms f g) i (pairT x y) ≐ inst2 f i x * inst2 g i y := by
  have e : inst2 (terms f g) i (pairT x y) =
      inst2 (fstB f) i (pairT x y) * inst2 (sndB g) i (pairT x y) := by
    simp only [inst2,terms,PTm.subst_mul]
  rw [e,inst2_fstB,inst2_sndB]
  exact congrMul (congrInst2 _ (.eqRefl _) (fst_pair _ _)) (congrInst2 _ (.eqRefl _) (snd_pair _ _))

theorem dot_symm (f g : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] dot f g N x y ≐ dot g f N y x := by
  unfold dot
  apply sum_congr_bounded
  ipra_enter [_hi]
  exact (terms_at _ _ _ _ _).eqTrans ((mul_comm _ _).eqTrans (terms_at _ _ _ _ _).eqSymm)

theorem dot_same (f g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] dot f g N x x ≐ ap2 (sumF (f*g)) N x := by
  unfold dot
  apply sum_congr_bounded
  ipra_enter [_hi]
  simpa only [inst2,PTm.subst_mul,Syn.shift] using terms_at (Γ := _) f g (var 0) (Syn.shift x) (Syn.shift x)

theorem row_at (A : PTm 3) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB A) j (pairT i x) ≐ inst3 A i j x := by
  rw [inst2_rowB]
  exact congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)

theorem col_at (A : PTm 3) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB A) i (pairT j x) ≐ inst3 A i j x := by
  rw [inst2_colB]
  exact congrInst3 _ (.eqRefl _) (fst_pair _ _) (snd_pair _ _)

private def against (f : PTm 2) (A : PTm 3) : PTm 3 :=
  inst2 f (var 0) (fstT (var 2)) * inst3 A (var 0) (var 1) (sndT (var 2))

private theorem against_at (f : PTm 2) (A : PTm 3) (i j x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (against f A) i j (pairT x y) ≐ inst2 f i x * inst3 A i j y := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT x y] (against f A) ≐ _
  simp only [against,PTm.subst_mul,subst_inst2,subst_fstT,subst_sndT,subst_inst3,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact congrMul (congrInst2 _ (.eqRefl _) (fst_pair _ _))
    (congrInst3 _ (.eqRefl _) (.eqRefl _) (snd_pair _ _))

private theorem sum_columns (f : PTm 2) (A : PTm 3) (N M x y : PTm n) :
    Γ ⊢[PRAAx] dot f (oB A) N x (pairT M y) ≐
      ap2 (sumF (pB (against f A))) M (pairT N (pairT x y)) := by
  unfold dot
  refine Prf.eqTrans (sum_congr_bounded _ _ _ _ _ ?_) (fubini _ _ _ _)
  ipra_enter [_hi]
  refine (terms_at _ _ _ _ _).eqTrans ((congrMul (.eqRefl _) (oB_at _ _ _ _)).eqTrans ?_)
  refine Prf.eqSymm ((oB_at _ _ _ _).eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_))
  ipra_enter [_hj]
  exact (row_at _ _ _ _).eqTrans ((against_at _ _ _ _ _ _).eqTrans
    (congrMul (.eqRefl _) (row_at _ _ _ _).eqSymm))

private theorem column_dot (f : PTm 2) (A : PTm 3) (N j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (against f A)) j (pairT N (pairT x y)) ≐
      dot f (colB A) N x (pairT j y) := by
  unfold dot
  refine (pB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hi]
  exact (col_at _ _ _ _).eqTrans ((against_at _ _ _ _ _ _).eqTrans
    ((congrMul (.eqRefl _) (col_at _ _ _ _).eqSymm).eqTrans (terms_at _ _ _ _ _).eqSymm))

def pairedAt (f g : PTm 2) (A B : PTm 3) (N M K x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    dot f (colB A) (Syn.shift N) (Syn.shift x) (pairT (var 0) (Syn.shift y)) ≐
    Syn.shift K * dot g (colB B) (Syn.shift N) (Syn.shift x) (pairT (var 0) (Syn.shift y)))

ipra_subst pairedAt [Syn.subst_shift,Syn.shift_subst]

theorem aggregate {f g : PTm 2} {A B : PTm 3} {N M K x y : PTm n}
    (h : Γ ⊢[PRAAx] pairedAt f g A B N M K x y) :
    Γ ⊢[PRAAx] dot f (oB A) N x (pairT M y) ≐ K*dot g (oB B) N x (pairT M y) := by
  refine (sum_columns _ _ _ _ _ _).eqTrans
    (Prf.eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_) (congrMul (.eqRefl _) (sum_columns _ _ _ _ _ _).eqSymm))
  ipra_enter [hj]
  exact (column_dot _ _ _ _ _ _).eqTrans ((h.allOpen.wk.impE hj).eqTrans
    (congrMul (.eqRefl _) (column_dot _ _ _ _ _ _).eqSymm))

def proportional (A B C D : PTm 3) (N M K y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    pairedAt (colB A) (colB C) B D (Syn.shift N) (Syn.shift M) (Syn.shift K)
      (pairT (var 0) (Syn.shift y)) (Syn.shift y))

ipra_subst proportional [Syn.subst_shift,Syn.shift_subst]

theorem sum_gram {A B C D : PTm 3} {N M K y : PTm n}
    (h : Γ ⊢[PRAAx] proportional A B C D N M K y) :
    Γ ⊢[PRAAx] dot (oB A) (oB B) N (pairT M y) (pairT M y) ≐
      K*dot (oB C) (oB D) N (pairT M y) (pairT M y) := by
  refine (dot_symm _ _ _ _ _).eqTrans
    (Prf.eqTrans (aggregate ?_) (congrMul (.eqRefl _) (dot_symm _ _ _ _ _)))
  unfold pairedAt
  ipra_enter [hi]
  have e := aggregate (h.allOpen.wk.impE hi)
  exact (dot_symm _ _ _ _ _).eqTrans (e.eqTrans (congrMul (.eqRefl _) (dot_symm _ _ _ _ _)))

#print axioms sum_gram

end LeanProofs.IPRA.Foundations.NaturalGram
