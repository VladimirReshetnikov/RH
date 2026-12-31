import IPRADerivations.Algebra.QuadraticFrameColumns
import IPRADerivations.Algebra.QuadraticMatrixRepresentation

/-! # Linearity of a two-sided frame change on basis columns

Arranging the products A (Xₜ B) in columns and applying weights Wₜ
computes A (Z B) whenever Z is the corresponding linear combination
of the Xₜ. Both block dimensions and the number of columns vary. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem frame_column (A X B : QBody) (a b : ZT n) (M N i j p x t : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((A.mul (rightFamily X B)).cell i t
      (mulArgs a b M (pairT p x) (rightArgs a b N j p x)))
      (twoSided A X B a b M N i j (pairT p x) (pairT p (pairT t x)) (pairT p x)) := by
  refine qt_trans (A.mul_at (rightFamily X B) a b M i t _ _) ?_
  refine product_right A (rightFamily X B) (X.mul B) a b M i t j _ _ _ (.allImpI ?_)
  simp only [mulArgs,rightArgs,Syn.shift,subst_args,subst_pairT]
  ipra_scope k sh Δ
  exact qt_trans (right_family_at X B (liftZ a) (liftZ b) (sh N) k (sh j) (sh p) (sh x) (sh t))
    (qt_symm (mul_at X B _ _ _ _ _ _ _))

theorem frame_combination (A X B W Z : QBody) (a b : ZT n) (M N D i j r p x y z : PTm n)
    (h : Γ ⊢[PRAAx] represents X W Z a b M N D r p x y z) :
    Γ ⊢[PRAAx] QT.eqFm (product (A.mul (rightFamily X B)) W a b D i r
      (mulArgs a b M (pairT p x) (rightArgs a b N j p x)) y)
      (twoSided A Z B a b M N i j (pairT p x) z (pairT p x)) := by
  refine qt_trans (qt_symm (product_assoc A (rightFamily X B) W a b M D i r _ _ y)) ?_
  exact product_right A ((rightFamily X B).mul W) (Z.mul B) a b M i r j _ _ _
    (represents_right X B W Z a b M N D j r p x y z h)

theorem frame_linear (A X B W Z : QBody) (T U V R D p x y z i j k r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j V) (hk : Γ ⊢[PRAAx] lt k R)
    (h : Γ ⊢[PRAAx] represents X W Z (-ZT.ofNat T) (ZT.ofNat one) (U*R) (V*R) D r p x y z) :
    Γ ⊢[PRAAx] QT.eqFm (product (frameColumns A X B) W (-ZT.ofNat T) (ZT.ofNat one)
      D ((i*V+j)*R+k) r (pairT p (slotArgs T U V R x)) y)
      (twoSided A Z B (-ZT.ofNat T) (ZT.ofNat one) (U*R) (V*R) (i*R+k) j
        (pairT p x) z (pairT p x)) := by
  refine qt_trans ?_ (frame_combination A X B W Z _ _ _ _ _ (i*R+k) j r p x y z h)
  refine product_left _ _ _ _ _ _ _ _ _ _ _ _ (.allImpI ?_)
  simp only [slotArgs,mulArgs,rightArgs,Syn.shift,subst_args,subst_pairT,ZT.subst_neg,
    ZT.subst_ofNat,PTm.subst_mul,PTm.subst_add,one,PTm.subst_succ,PTm.subst_zero]
  ipra_scope t sh Δ
  have v := frame_columns_at (Γ := Δ) A X B (sh T) (sh U) (sh V) (sh R) (sh x) (sh p)
    (sh i) (sh j) (sh k) t (Order.shift_lt hj).wk (Order.shift_lt hk).wk
  exact qt_trans v (qt_symm (frame_column A X B _ _ _ _ _ _ _ _ _))

#print axioms frame_column
#print axioms frame_combination
#print axioms frame_linear

end LeanProofs.IPRA.QBody
