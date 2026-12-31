import IPRADerivations.Algebra.QuadraticRows
import IPRADerivations.Foundations.SignedMatrixProduct
import IPRADerivations.Foundations.SignedTupleSum

/-! # Scalar multiplication and rectangular sums in a quadratic order

Both summation bounds and the coefficients of the order may vary.
The column sums read the same table through its transpose. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ liftQ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_mul (f g : QBody) (a b : ZT n) (w : QT n) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (f.val (var 0) (Syn.shift x))
        (QT.mul (liftZ a) (liftZ b) (liftQ w) (g.val (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] QT.eqFm (f.sum N x) (QT.mul a b w (g.sum N y)) := by
  refine .andI ?_ ?_
  · have e := ZB.sum_linear (Γ := Γ) f.re g.re g.im N x y y (ZT.ofNat one) w.re (a*w.im) (by
      refine .allImpI ?_
      simp only [ZT.subst_mul,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]
      ipra_zlc [QT.mul,liftZ,liftQ,val] h.allImpOpen.andE₁)
    ipra_zlc [sum,QT.mul] e
  · have e := ZB.sum_linear (Γ := Γ) f.im g.re g.im N x y y (ZT.ofNat one) w.im (w.re+b*w.im) (by
      refine .allImpI ?_
      simp only [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]
      ipra_zlc [QT.mul,liftZ,liftQ,val] h.allImpOpen.andE₂)
    ipra_zlc [sum,QT.mul] e

theorem sum_exchange (f g X : QBody) (M N x y z : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      QT.eqFm (f.val (var 0) (Syn.shift x))
        (X.sum (Syn.shift N) (pairT (var 0) (Syn.shift z)))))
    (cols : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (g.val (var 0) (Syn.shift y))
        (X.transpose.sum (Syn.shift M) (pairT (var 0) (Syn.shift z))))) :
    Γ ⊢[PRAAx] QT.eqFm (f.sum M x) (g.sum N y) := by
  refine .andI
    (ZB.sum_exchange f.re X.re g.re X.transpose.re M N x z y z
      (.allImpI rows.allImpOpen.andE₁) (.allImpI cols.allImpOpen.andE₁) (.allImpI (.allImpI ?_)))
    (ZB.sum_exchange f.im X.im g.im X.transpose.im M N x z y z
      (.allImpI rows.allImpOpen.andE₂) (.allImpI cols.allImpOpen.andE₂) (.allImpI (.allImpI ?_)))
  · exact ZT.eq_symm (X.transpose_at (var 1) (var 0) (Syn.shift (Syn.shift z))).andE₁
  · exact ZT.eq_symm (X.transpose_at (var 1) (var 0) (Syn.shift (Syn.shift z))).andE₂

#print axioms sum_mul
#print axioms sum_exchange

end LeanProofs.IPRA.QBody
