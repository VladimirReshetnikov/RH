import IPRADerivations.Algebra.QuadraticFrameComposition
import IPRADerivations.Algebra.QuadraticPullback

/-! # Transport of pairings through a modular Gram identity

The scale in U* G U ≡ e H need not be invertible. Both coordinates
of the pairing transform modulo the same modulus, even at primes
dividing the scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_mod_scale_left (A B D : QBody) (a b e : ZT n) (K N i j x y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      congr (A.cell (Syn.shift i) (var 0) (Syn.shift x))
        (scale (liftZ e) (D.cell (Syn.shift i) (var 0) (Syn.shift z))) (Syn.shift K))) :
    Γ ⊢[PRAAx] congr (product A B a b N i j x y) (scale e (product D B a b N i j z y)) K := by
  refine congr_trans (congr_of_eq hk (product_flip _ _ _ _ _ _ _ _ _))
    (congr_trans (product_mod_scale_right _ _ D.transpose a b e _ _ _ _ _ _ z hk (.allImpI ?_))
      (congr_scale e hk (congr_symm (congr_of_eq hk (product_flip _ _ _ _ _ _ _ _ _)))))
  have k := (Order.shift_one_le hk).wk (ψ := lt (var 0) (Syn.shift N))
  exact congr_trans (congr_of_eq k (A.transpose_at _ _ _))
    (congr_trans h.allImpOpen (congr_scale (liftZ e) k (congr_symm (congr_of_eq k (D.transpose_at _ _ _)))))

def scaledCongr (G H : QBody) (e : ZT n) (K N g h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      congr (G.cell (var 1) (var 0) (Syn.shift (Syn.shift g)))
        (scale (liftZ (liftZ e)) (H.cell (var 1) (var 0) (Syn.shift (Syn.shift h))))
        (Syn.shift (Syn.shift K))))

theorem two_sided_mod_scale (A G H B : QBody) (a b e : ZT n) (K N i j x g h y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (m : Γ ⊢[PRAAx] scaledCongr G H e K N g h) :
    Γ ⊢[PRAAx] congr (twoSided A G B a b N N i j x g y)
      (scale e (twoSided A H B a b N N i j x h y)) K := by
  refine product_mod_scale_right _ _ _ _ _ _ _ _ _ _ _ _ _ hk ?_
  ipra_enter [_hi] with [hk] using [mulArgs,subst_args,subst_pairT]
  ipra_scope r sh Δ
  have t := product_mod_scale_left G B H (liftZ a) (liftZ b) (liftZ e) (sh K) (sh N) r
    (sh j) (sh g) (sh y) (sh h) hk m.allImpOpen
  exact congr_trans (congr_of_eq hk (mul_at G B _ _ _ _ _ _ _))
    (congr_trans t (congr_scale _ hk (congr_symm (congr_of_eq hk (mul_at H B _ _ _ _ _ _ _)))))

theorem pullback_mod (U G H X Y : QBody) (a b e : ZT n) (K M N i j u g h x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (m : Γ ⊢[PRAAx] scaledCongr (pullback U G) H e K N (pullbackArgs a b M u g) h) :
    Γ ⊢[PRAAx] congr
      (twoSided (conjugateTranspose (U.mul X)) G (U.mul Y) a b M M i j
        (conjArgs b (mulArgs a b N u x)) g (mulArgs a b N u y))
      (scale e (twoSided (conjugateTranspose X) H Y a b N N i j (conjArgs b x) h y)) K :=
  congr_trans (congr_of_eq hk (pullback_pair U G X Y a b M N i j u g x y))
    (two_sided_mod_scale _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk m)

#print axioms product_mod_scale_left
#print axioms two_sided_mod_scale
#print axioms pullback_mod

end LeanProofs.IPRA.QBody
