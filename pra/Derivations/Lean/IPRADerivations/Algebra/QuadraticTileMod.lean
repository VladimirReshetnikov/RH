import IPRADerivations.Algebra.QuadraticRectangleMod
import IPRADerivations.Algebra.QuadraticTileIntertwining

/-! # Restricting congruences to square blocks and multiplying them

A pair of matrix congruences gives entrywise congruence of the product.
The factors may have different parameter codes and rectangular shapes. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.QBody

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D : QBody} {K M N L x y z w : PTm n}

theorem tile_rect_mod {m i j : PTm n} (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] rectMod A B K (M*m) (N*m) x y)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rectMod (tile A) (tile B) K m m (tileArgs m i j x) (tileArgs m i j y) := by
  unfold rectMod
  ipra_enter [hr,hs] with [hk,e,hi,hj] using [subst_rectMod,tileArgs,subst_pairT]
  exact congr_trans (congr_of_eq hk (tile_at A _ _ _ _ _ _)) (congr_trans
    (rect_mod_at A B _ _ _ _ _ _ _ e (Order.mul_add_lt_mul hi hr) (Order.mul_add_lt_mul hj hs))
    (congr_symm (congr_of_eq hk (tile_at B _ _ _ _ _ _))))

theorem product_rect_mod (a b : ZT n) {i j : PTm n} (hk : Γ ⊢[PRAAx] le one K)
    (left : Γ ⊢[PRAAx] rectMod A B K M N x y) (right : Γ ⊢[PRAAx] rectMod C D K N L z w)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] congr (product A C a b N i j x z) (product B D a b N i j y w) K := by
  refine product_mod A B C D a b K N i i j j x y z w hk ?_ ?_
  · ipra_enter [hr] with [left,hi] using [subst_rectMod]
    exact rect_mod_at A B _ _ _ _ _ _ _ left hi hr
  · ipra_enter [hr] with [right,hj] using [subst_rectMod]
    exact rect_mod_at C D _ _ _ _ _ _ _ right hr hj

#print axioms tile_rect_mod
#print axioms product_rect_mod

end LeanProofs.IPRA.QBody
