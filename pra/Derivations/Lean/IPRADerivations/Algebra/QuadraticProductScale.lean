import IPRADerivations.Algebra.QuadraticMatrixSelector
import IPRADerivations.Algebra.QuadraticProductCongruence

/-! # Factoring a signed integer out of a column

The scale only has to be common to the terms of the selected column.
When its square is one, applying it twice restores the coordinate selector. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_scale (F G : QBody) (e : ZT n) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (F.val (var 0) (Syn.shift x))
        (scale (liftZ e) (G.val (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] QT.eqFm (F.sum N x) (scale e (G.sum N y)) := by
  refine .andI ?_ ?_ <;> apply ZT.derive <;> rw [scale,ZT.toZ_mul]
  · exact ZB.toZ_sum_scale F.re G.re e N x y (.allImpI h.allImpOpen.andE₁)
  · exact ZB.toZ_sum_scale F.im G.im e N x y (.allImpI h.allImpOpen.andE₂)

private theorem mul_scale_right (a b e : ZT n) (u : QT n) {v w t : QT n}
    (h : Γ ⊢[PRAAx] QT.eqFm v (scale e w)) (d : Γ ⊢[PRAAx] QT.eqFm t (QT.mul a b u w)) :
    Γ ⊢[PRAAx] QT.eqFm (QT.mul a b u v) (scale e t) := by
  refine .andI ?_ ?_
  · ipra_zlc [QT.mul,scale] ZT.toZ Γ u.re * h.andE₁ +
      ZT.toZ Γ a * ZT.toZ Γ u.im * h.andE₂ - ZT.toZ Γ e * d.andE₁
  · ipra_zlc [QT.mul,scale] ZT.toZ Γ u.im * h.andE₁ +
      (ZT.toZ Γ u.re + ZT.toZ Γ b * ZT.toZ Γ u.im) * h.andE₂ - ZT.toZ Γ e * d.andE₂

theorem product_scale_right (A B D : QBody) (a b e : ZT n) (N i j x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (B.cell (var 0) (Syn.shift j) (Syn.shift y))
        (scale (liftZ e) (D.cell (var 0) (Syn.shift j) (Syn.shift z))))) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b N i j x y)
      (scale e (product A D a b N i j x z)) := by
  refine sum_scale _ _ _ _ _ _ (.allImpI ?_)
  simp only [termArgs,Syn.shift,subst_args,subst_pairT]
  ipra_scope k sh Δ
  refine qt_trans (terms_at A B (liftZ a) (liftZ b) (sh i) (sh j) (sh x) (sh y) k) ?_
  exact mul_scale_right (liftZ a) (liftZ b) (liftZ e) (A.cell (sh i) k (sh x))
    h.allImpOpen (terms_at A D (liftZ a) (liftZ b) (sh i) (sh j) (sh x) (sh z) k)

theorem selector_sign (e c : ZT n) (i j : PTm n) (he : Γ ⊢[PRAAx] ZT.eq (e*e) (ZT.ofNat one)) :
    Γ ⊢[PRAAx] QT.eqFm (scale e (selector (e*c) i j)) (selector c i j) := by
  refine .andI ?_ ?_
  · ipra_zlc [scale,selector] ZT.toZ Γ c * ZT.toZ Γ (ZT.ofNat (eqb j i)) * he
  · apply ZT.derive
    simp [scale,selector,ZT.toZ_mul,ZT.toZ_ofNat]

#print axioms sum_scale
#print axioms product_scale_right
#print axioms selector_sign

end LeanProofs.IPRA.QBody
