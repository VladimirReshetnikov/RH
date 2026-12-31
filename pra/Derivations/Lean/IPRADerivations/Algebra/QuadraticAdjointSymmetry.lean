import IPRADerivations.Algebra.QuadraticDiagonalAdjoint
import IPRADerivations.Algebra.QuadraticScaledAdjoint

/-! # Reversing an adjoint relation up to sign

For a symmetric integer form G, taking adjoints exchanges the two
matrices. A factor e with e² = 1 stays on the same side. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem qt_scale_eq {e f : ZT n} (u : QT n) (h : Γ ⊢[PRAAx] ZT.eq e f) :
    Γ ⊢[PRAAx] QT.eqFm (scale e u) (scale f u) := by
  refine .andI ?_ ?_
  · ipra_zlc [scale] ZT.toZ Γ u.re * h
  · ipra_zlc [scale] ZT.toZ Γ u.im * h

theorem scale_sign_twice (e : ZT n) (u : QT n) (h : Γ ⊢[PRAAx] ZT.eq (e*e) (ZT.ofNat one)) :
    Γ ⊢[PRAAx] QT.eqFm (scale e (scale e u)) u :=
  qt_trans (scale_product e e u) (qt_trans (qt_scale_eq u h) (qt_scale_one u))

theorem symmetric_adjoint (G : ZB) (b : ZT n) (N p i j : PTm n)
    (hs : Γ ⊢[PRAAx] ZB.symmetric G N p)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] QT.eqFm ((conjugateTranspose (integerMatrix G)).cell i j (conjArgs b p))
      ((integerMatrix G).cell i j p) := by
  refine qt_trans (conjugate_transpose_at _ _ _ _ _) ?_
  simp only [integerMatrix,cell,val,ZB.val_zero,QT.conj]
  refine .andI (ZT.eq_trans ?_ (ZB.symmetric_at hs hj hi)) ?_ <;> ipra_lc

theorem sign_reverse_entry (A B : QBody) (G : ZB) (a b e : ZT n) (N x y g i j : PTm n)
    (hs : Γ ⊢[PRAAx] ZB.symmetric G N g) (he : Γ ⊢[PRAAx] ZT.eq (e*e) (ZT.ofNat one))
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (t : Γ ⊢[PRAAx] scaledAdjointEntry A B (integerMatrix G) a b e N x y g j i) :
    Γ ⊢[PRAAx] scaledAdjointEntry B A (integerMatrix G) a b e N y x g i j := by
  let R := integerMatrix G
  have left : Γ ⊢[PRAAx] QT.eqFm (QT.conj b (product (conjugateTranspose A) R a b N j i
      (conjArgs b x) g)) (product R A a b N i j g x) := by
    refine qt_trans (product_adjoint _ _ _ _ _ _ _ _ _) (product_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_)
    · ipra_enter [hk] with [hi,hs] using [subst_conjArgs,ZB.subst_symmetric]
      exact symmetric_adjoint _ _ _ _ _ _ hs hi hk
    · ipra_enter [_hk] using [subst_conjArgs]
      exact conjugate_transpose_twice _ _ _ _ _
  have right : Γ ⊢[PRAAx] QT.eqFm (QT.conj b (product R B a b N j i g y))
      (product (conjugateTranspose B) R a b N i j (conjArgs b y) g) := by
    refine qt_trans (product_adjoint _ _ _ _ _ _ _ _ _) (product_right _ _ _ _ _ _ _ _ _ _ _ _ ?_)
    ipra_enter [hk] with [hj,hs] using [subst_conjArgs,ZB.subst_symmetric]
    exact symmetric_adjoint _ _ _ _ _ _ hs hk hj
  have c : Γ ⊢[PRAAx] QT.eqFm (QT.conj b (scale e (product R B a b N j i g y)))
      (scale e (QT.conj b (product R B a b N j i g y))) := by
    refine .andI ?_ ?_ <;> apply ZT.derive <;>
      simp only [QT.conj,scale,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_neg] <;> ring
  exact qt_trans (qt_symm right) (qt_trans (qt_symm (scale_sign_twice _ _ he))
    (qt_scale e (qt_trans (qt_symm c) (qt_trans (qt_symm (qt_conjugate b t)) left))))

theorem sign_reverse (A B : QBody) (G : ZB) (a b e : ZT n) (N x y g : PTm n)
    (hs : Γ ⊢[PRAAx] ZB.symmetric G N g) (he : Γ ⊢[PRAAx] ZT.eq (e*e) (ZT.ofNat one))
    (t : Γ ⊢[PRAAx] scaledAdjoint A B (integerMatrix G) a b e N x y g) :
    Γ ⊢[PRAAx] scaledAdjoint B A (integerMatrix G) a b e N y x g := by
  unfold scaledAdjoint scaledAdjointRow
  ipra_enter [hi,hj] with [hs,he,t] using
    [ZB.subst_symmetric,subst_scaledAdjoint,liftZ,ZT.subst_mul,ZT.subst_eq,ZT.subst_ofNat]
  exact sign_reverse_entry _ _ _ _ _ _ _ _ _ _ _ _ hs he hi hj
    (scaled_adjoint_at _ _ _ _ _ _ _ _ _ _ _ _ t hj hi)

#print axioms qt_scale_eq
#print axioms scale_sign_twice
#print axioms symmetric_adjoint
#print axioms sign_reverse_entry
#print axioms sign_reverse

end LeanProofs.IPRA.QBody
