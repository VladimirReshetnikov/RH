import IPRADerivations.Algebra.QuadraticRectangleMod
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticPatchedProduct
import IPRADerivations.Foundations.SignedActionBlocks

/-! # Congruent patched operators on a common input column

An operator patched at K acts on a common column. Its output can also
be computed prime by prime and patched in blocks at a divisor S of K.
This comparison allows both the operator program and its input code to vary. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rect_mod_parts (A B : QBody) (K M N x z : PTm n)
    (e : Γ ⊢[PRAAx] rectMod A B K M N x z) :
    Γ ⊢[PRAAx] ZB.blockMod A.re B.re M N x z K ⋏ ZB.blockMod A.im B.im M N x z K := by
  refine .andI (.allImpI (.allImpI ?_)) (.allImpI (.allImpI ?_))
  · rw [shift_pairT,shift_pairT]
    exact e.allImpOpen.allImpOpen.andE₁
  · rw [shift_pairT,shift_pairT]
    exact e.allImpOpen.allImpOpen.andE₂

/-- No bound on the column index of the common right factor is needed. -/
theorem product_rect_mod_left (A B W : QBody) (a b : ZT n) (S M N i j x z y : PTm n)
    (hs : Γ ⊢[PRAAx] le one S) (e : Γ ⊢[PRAAx] rectMod A B S M N x z)
    (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] congr (product A W a b N i j x y) (product B W a b N i j z y) S := by
  refine product_mod_left A B W a b S N i i j x z y hs ?_
  ipra_enter [ht] with [e,hi] using [subst_rectMod]
  exact rect_mod_at A B _ _ _ _ _ _ _ e hi ht

theorem patch_blocks_mod (A B W : QBody) (a b : ZT n) (L R N j K S x z y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hs : Γ ⊢[PRAAx] le one S)
    (d : Γ ⊢[PRAAx] dvd S K)
    (e : Γ ⊢[PRAAx] rectMod (patch A) (patch B) K (L*R) N (pairT K x) (pairT K z)) :
    Γ ⊢[PRAAx] rectMod (patch (blocks A W)) (patch (blocks B W)) S L R
      (pairT S (blockArgs a b R N j x y)) (pairT S (blockArgs a b R N j z y)) := by
  have r := rect_mod_restrict _ _ _ _ _ _ _ _ hk d e
  unfold rectMod
  ipra_enter [hi,hc] with [r,hk,hs,d] using
    [subst_rectMod,subst_pairT,blockArgs,subst_args,dvd,rem,subst_ap2]
  ipra_scope [i,c] sh Δ shifting [R,N,j,K,S,x,z,y]
  let u := liftZ (liftZ a)
  let v := liftZ (liftZ b)
  exact congr_trans (congr_symm (patch_blocks_restrict A W u v N' R' K' S' x' y' i j' c hk d))
    (congr_trans (product_rect_mod_left _ _ W u v _ _ _ _ j' _ _ y' hs r
        (Order.mul_add_lt_mul hi hc))
      (patch_blocks_restrict B W u v N' R' K' S' z' y' i j' c hk d))

#print axioms rect_mod_parts
#print axioms product_rect_mod_left
#print axioms patch_blocks_mod

end LeanProofs.IPRA.QBody
