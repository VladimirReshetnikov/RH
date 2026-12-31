import IPRADerivations.Algebra.QuadraticMatrixMod
import IPRADerivations.Algebra.QuadraticPullback

/-! # Two columns determine a pulled back entry modulo K

The entry at (i,j) of U* G U depends only on the residues of
columns i and j of U. The coefficients of G can be arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (subst_remainder same_residue same_remainder_difference quotient)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u v : QT n} {K : PTm n}

theorem congr_conj (b : ZT n) (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] congr u v K) :
    Γ ⊢[PRAAx] congr (QT.conj b u) (QT.conj b v) K := by
  let y := quotient u.im K - quotient v.im K
  have i := same_remainder_difference _ _ K hk h.andE₂
  refine .andI (same_residue K _ _ (quotient u.re K - quotient v.re K + b*y) hk ?_)
    (same_residue K _ _ (-y) hk ?_)
  · ipra_zlc [QT.conj,y] same_remainder_difference _ _ K hk h.andE₁ + ZT.toZ Γ b * i
  · ipra_zlc [QT.conj,y] -i

def columnMod (U V : QBody) (K M j x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    congr (U.cell (var 0) (Syn.shift j) (Syn.shift x))
      (V.cell (var 0) (Syn.shift j) (Syn.shift y)) (Syn.shift K))

ipra_subst columnMod [congr,cell,val,subst_pairT,subst_remainder,ZB.subst_val]

theorem adjoint_row_mod (U V : QBody) (b : ZT n) (K M i x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] columnMod U V K M i x y) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      congr ((conjugateTranspose U).cell (Syn.shift i) (var 0) (Syn.shift (conjArgs b x)))
        ((conjugateTranspose V).cell (Syn.shift i) (var 0) (Syn.shift (conjArgs b y))) (Syn.shift K)) := by
  ipra_enter [_hr] with [hk] using [conjArgs,subst_pairT]
  exact congr_trans (congr_of_eq hk (conjugate_transpose_at U (liftZ b) _ _ _))
    (congr_trans (congr_conj (liftZ b) hk h.allImpOpen)
      (congr_symm (congr_of_eq hk (conjugate_transpose_at V (liftZ b) _ _ _))))

theorem mul_column_mod (G U V : QBody) (a b : ZT n) (K M j g x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] columnMod U V K M j x y) :
    Γ ⊢[PRAAx] columnMod (G.mul U) (G.mul V) K M j (mulArgs a b M g x) (mulArgs a b M g y) := by
  unfold columnMod
  ipra_enter [_hr] with [hk,h] using [subst_columnMod,mulArgs,subst_args,subst_pairT]
  ipra_scope r sh Δ
  have e := product_mod_right G U V (liftZ a) (liftZ b) (sh K) (sh M) r (sh j) (sh j)
    (sh g) (sh x) (sh y) hk h
  exact congr_trans (congr_of_eq hk (mul_at G U _ _ _ _ _ _ _))
    (congr_trans e (congr_symm (congr_of_eq hk (mul_at G V _ _ _ _ _ _ _))))

theorem pullback_entry_mod (U V G : QBody) (a b : ZT n) (K M i j x y g : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] columnMod U V K M i x y)
    (hj : Γ ⊢[PRAAx] columnMod U V K M j x y) :
    Γ ⊢[PRAAx] congr ((pullback U G).cell i j (pullbackArgs a b M x g))
      ((pullback V G).cell i j (pullbackArgs a b M y g)) K :=
  congr_trans (congr_of_eq hk (pullback_at _ _ _ _ _ _ _ _ _))
    (congr_trans (product_mod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk
      (adjoint_row_mod U V b K M i x y hk hi) (mul_column_mod G U V a b K M j g x y hk hj))
      (congr_symm (congr_of_eq hk (pullback_at _ _ _ _ _ _ _ _ _))))

#print axioms congr_conj
#print axioms adjoint_row_mod
#print axioms mul_column_mod
#print axioms pullback_entry_mod

end LeanProofs.IPRA.QBody
