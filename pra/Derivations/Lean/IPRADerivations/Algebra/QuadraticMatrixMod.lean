import IPRADerivations.Algebra.QuadraticImageCongruence
import IPRADerivations.Algebra.QuadraticMatrixProduct

/-! # Congruences for products of quadratic matrices

An output entry only needs the residues of the corresponding row and
column. The comparison allows different indices and parameter codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (image_mod)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u v w : QT n} {K : PTm n}

def congr (u v : QT n) (D : PTm n) :=
  remainder u.re D ≐ remainder v.re D ⋏ remainder u.im D ≐ remainder v.im D

theorem congr_of_eq (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] QT.eqFm u v) :
    Γ ⊢[PRAAx] congr u v K :=
  .andI (remainder_congr hk h.andE₁) (remainder_congr hk h.andE₂)

theorem congr_refl : Γ ⊢[PRAAx] congr u u K := .andI (.eqRefl _) (.eqRefl _)

theorem congr_symm (h : Γ ⊢[PRAAx] congr u v K) : Γ ⊢[PRAAx] congr v u K :=
  .andI h.andE₁.eqSymm h.andE₂.eqSymm

theorem congr_trans (h : Γ ⊢[PRAAx] congr u v K) (g : Γ ⊢[PRAAx] congr v w K) :
    Γ ⊢[PRAAx] congr u w K :=
  .andI (h.andE₁.eqTrans g.andE₁) (h.andE₂.eqTrans g.andE₂)

theorem product_mod (A A' B B' : QBody) (a b : ZT n) (K N i i' j j' x x' y y' : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      congr (A.cell (Syn.shift i) (var 0) (Syn.shift x))
        (A'.cell (Syn.shift i') (var 0) (Syn.shift x')) (Syn.shift K)))
    (g : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      congr (B.cell (var 0) (Syn.shift j) (Syn.shift y))
        (B'.cell (var 0) (Syn.shift j') (Syn.shift y')) (Syn.shift K))) :
    Γ ⊢[PRAAx] congr (product A B a b N i j x y) (product A' B' a b N i' j' x' y') K := by
  have t : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      congr (B.transpose.val (var 0) (Syn.shift (pairT j y)))
        (B'.transpose.val (var 0) (Syn.shift (pairT j' y'))) (Syn.shift K)) := by
    refine .allImpI ?_
    rw [shift_pairT,shift_pairT]
    ipra_scope k sh Δ
    have pos : Δ ⊢[PRAAx] le one (sh K) := (Order.shift_one_le hk).wk
    exact congr_trans (congr_of_eq pos (B.transpose_at k (sh j) (sh y)))
      (congr_trans g.allImpOpen (congr_symm (congr_of_eq pos (B'.transpose_at k (sh j') (sh y')))))
  refine congr_trans (congr_of_eq hk (product_image A B a b N i j x y))
    (congr_trans ?_ (congr_symm (congr_of_eq hk (product_image A' B' a b N i' j' x' y'))))
  refine image_mod B.transpose.re B.transpose.im A.re A.im B'.transpose.re B'.transpose.im
    A'.re A'.im a b K N (pairT j y) (pairT i x) (pairT j' y') (pairT i' x') hk
    (.allImpI t.allImpOpen.andE₁) (.allImpI t.allImpOpen.andE₂) (.allImpI ?_) (.allImpI ?_)
  · rw [shift_pairT,shift_pairT]
    exact h.allImpOpen.andE₁
  · rw [shift_pairT,shift_pairT]
    exact h.allImpOpen.andE₂

theorem product_mod_left (A A' B : QBody) (a b : ZT n) (K N i i' j x x' y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      congr (A.cell (Syn.shift i) (var 0) (Syn.shift x))
        (A'.cell (Syn.shift i') (var 0) (Syn.shift x')) (Syn.shift K))) :
    Γ ⊢[PRAAx] congr (product A B a b N i j x y) (product A' B a b N i' j x' y) K :=
  product_mod A A' B B a b K N i i' j j x x' y y hk h (.allImpI congr_refl)

theorem product_mod_right (A B B' : QBody) (a b : ZT n) (K N i j j' x y y' : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      congr (B.cell (var 0) (Syn.shift j) (Syn.shift y))
        (B'.cell (var 0) (Syn.shift j') (Syn.shift y')) (Syn.shift K))) :
    Γ ⊢[PRAAx] congr (product A B a b N i j x y) (product A B' a b N i j' x y') K :=
  product_mod A A B B' a b K N i i j j' x x y y' hk (.allImpI congr_refl) h

#print axioms congr_of_eq
#print axioms congr_refl
#print axioms congr_symm
#print axioms congr_trans
#print axioms product_mod
#print axioms product_mod_left
#print axioms product_mod_right

end LeanProofs.IPRA.QBody
