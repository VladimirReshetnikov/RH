import IPRADerivations.Algebra.QuadraticDiagonalAdjoint
import IPRADerivations.Algebra.QuadraticGramInverse
import IPRADerivations.Algebra.QuadraticRectangleMod

/-! # Equality of left and right inverses modulo K

When AB and BC are identities, applying the two inverse laws to
the same product ABC identifies A and C entry by entry. Conversely,
replacing the right factor by a congruent matrix preserves even
a scaled inverse law. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_rows_at (A B : QBody) (a b e : ZT n) (K N x y i : PTm n)
    (h : Γ ⊢[PRAAx] inverseRows A B a b e K N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] basisRow A B a b e K N N i i x y := by
  ipra_elim h at i with [hi] using [inverseRows,subst_basisRow,liftZ,ZT.subst_inst_shift]

theorem inverse_rows_unique (A B C : QBody) (a b : ZT n) (K N x y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] inverseRows A B a b (ZT.ofNat one) K N x y)
    (r : Γ ⊢[PRAAx] inverseRows B C a b (ZT.ofNat one) K N y z) :
    Γ ⊢[PRAAx] rectMod A C K N N x z := by
  unfold rectMod
  ipra_enter [hi,hj] with [hk,h,r] using [subst_inverseRows,ZT.subst_ofNat]
  have row := inverse_rows_at A B _ _ _ _ _ _ _ _ h hi
  have col := inverse_column B C _ _ _ _ _ _ _ _ hk hj r
  exact congr_trans (congr_symm (congr_of_eq hk (qt_scale_one _)))
    (congr_trans (congr_symm (column_basis_product A B C _ _ _ _ _ _ _ _ _ _ _ hk hj col))
      (congr_trans (basis_product A B C _ _ _ _ _ _ _ _ _ _ _ _ hk hi row)
        (congr_of_eq hk (qt_scale_one _))))

theorem inverse_rows_of_mod (B A C : QBody) (a b e : ZT n) (K N y x z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (g : Γ ⊢[PRAAx] inverseRows B A a b e K N y x)
    (d : Γ ⊢[PRAAx] rectMod A C K N N x z) :
    Γ ⊢[PRAAx] inverseRows B C a b e K N y z := by
  unfold inverseRows basisRow
  ipra_enter [hi,hj] with [hk,g,d] using [subst_inverseRows,subst_rectMod]
  have row := inverse_rows_at B A _ _ _ _ _ _ _ _ g hi
  refine congr_trans (congr_symm (product_mod_right B A C _ _ _ _ _ _ _ _ _ _ hk ?_))
    (basis_row_at B A _ _ _ _ _ _ _ _ _ _ _ row hj)
  ipra_enter [ht] with [d,hj] using [subst_rectMod]
  exact rect_mod_at A C _ _ _ _ _ _ _ d ht hj

theorem inverse_rows_iff_rect (A B C : QBody) (a b : ZT n) (K N x y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] inverseRows A B a b (ZT.ofNat one) K N x y)
    (g : Γ ⊢[PRAAx] inverseRows B A a b (ZT.ofNat one) K N y x) :
    Γ ⊢[PRAAx] Fm.iff (inverseRows B C a b (ZT.ofNat one) K N y z) (rectMod A C K N N x z) :=
  .iffI (.impI (inverse_rows_unique A B C a b K N x y z hk.wk h.wk Prf.hyp0))
    (.impI (inverse_rows_of_mod B A C a b _ K N y x z hk.wk g.wk Prf.hyp0))

#print axioms inverse_rows_at
#print axioms inverse_rows_unique
#print axioms inverse_rows_of_mod
#print axioms inverse_rows_iff_rect

end LeanProofs.IPRA.QBody
