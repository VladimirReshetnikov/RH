import IPRADerivations.Algebra.QuadraticWeightedAdjoint

/-! # Testing adjoints against a repeated form

The two products with a block diagonal form select exactly one
row or column block. Taking the conjugate transpose of that tile
exchanges the two block indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem qt_scale_one (u : QT n) : Γ ⊢[PRAAx] QT.eqFm (scale (ZT.ofNat one) u) u := by
  refine .andI ?_ ?_ <;> ipra_lc [scale]

theorem qt_conjugate (b : ZT n) {u v : QT n} (h : Γ ⊢[PRAAx] QT.eqFm u v) :
    Γ ⊢[PRAAx] QT.eqFm (QT.conj b u) (QT.conj b v) := by
  apply QT.derive (ZT.ofNat zero) b
  rw [QT.toQ_conj,QT.toQ_conj,QT.toQ_eq _ _ h]

theorem conjugate_tile_at (A : QBody) (b : ZT n) (N i j h k x : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((conjugateTranspose (tile A)).cell h k (conjArgs b (tileArgs N j i x)))
      ((tile (conjugateTranspose A)).cell h k (tileArgs N i j (conjArgs b x))) :=
  qt_trans (conjugate_transpose_at _ _ _ _ _)
    (qt_trans (qt_conjugate b (tile_at _ _ _ _ _ _ _))
      (qt_symm (qt_trans (tile_at _ _ _ _ _ _ _) (conjugate_transpose_at _ _ _ _ _))))

theorem tile_gram_left (G B : QBody) (a b : ZT n) (L N i j h k g y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] QT.eqFm
      (product (diagonal G) B a b (L*N) (i*N+h) (j*N+k) (diagonalArgs N g) y)
      (product G (tile B) a b N h k g (tileArgs N i j y)) := by
  refine product_diagonal_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hh ?_
  ipra_enter [_ht] using [tileArgs,subst_pairT]
  exact qt_symm (tile_at _ _ _ _ _ _ _)

theorem tile_gram_right (A G : QBody) (a b : ZT n) (L N i j h k x g : PTm n)
    (hj : Γ ⊢[PRAAx] lt j L) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] QT.eqFm
      (product A (diagonal G) a b (L*N) (i*N+h) (j*N+k) x (diagonalArgs N g))
      (product (tile A) G a b N h k (tileArgs N i j x) g) := by
  refine product_diagonal_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj hk ?_
  ipra_enter [_ht] using [tileArgs,subst_pairT]
  exact qt_symm (tile_at _ _ _ _ _ _ _)

theorem tile_gram_conjugate (A G : QBody) (a b : ZT n) (L N i j h k x g : PTm n)
    (hj : Γ ⊢[PRAAx] lt j L) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] QT.eqFm
      (product (conjugateTranspose A) (diagonal G) a b (L*N) (i*N+h) (j*N+k)
        (conjArgs b x) (diagonalArgs N g))
      (product (conjugateTranspose (tile A)) G a b N h k (conjArgs b (tileArgs N j i x)) g) := by
  refine qt_trans (tile_gram_right _ _ _ _ _ _ _ _ _ _ _ _ hj hk)
    (product_left _ _ _ _ _ _ _ _ _ _ _ _ ?_)
  ipra_enter [_ht] using [tileArgs,subst_conjArgs,subst_pairT]
  exact qt_symm (conjugate_tile_at _ _ _ _ _ _ _ _)

#print axioms qt_scale_one
#print axioms qt_conjugate
#print axioms conjugate_tile_at
#print axioms tile_gram_left
#print axioms tile_gram_right
#print axioms tile_gram_conjugate

end LeanProofs.IPRA.QBody
