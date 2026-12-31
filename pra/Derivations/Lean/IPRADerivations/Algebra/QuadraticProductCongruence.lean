import IPRADerivations.Algebra.QuadraticMatrixProduct

/-! # Equality of quadratic matrix products

A selected entry depends only on one row and one column. Exchanging
their roles and transposing both matrices preserves the result. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u v w : QT n}

theorem qt_refl : Γ ⊢[PRAAx] QT.eqFm u u := .andI (ZT.eq_refl _) (ZT.eq_refl _)

theorem qt_trans (h : Γ ⊢[PRAAx] QT.eqFm u v) (g : Γ ⊢[PRAAx] QT.eqFm v w) :
    Γ ⊢[PRAAx] QT.eqFm u w :=
  .andI (ZT.eq_trans h.andE₁ g.andE₁) (ZT.eq_trans h.andE₂ g.andE₂)

theorem qt_symm (h : Γ ⊢[PRAAx] QT.eqFm u v) : Γ ⊢[PRAAx] QT.eqFm v u :=
  .andI (ZT.eq_symm h.andE₁) (ZT.eq_symm h.andE₂)

theorem sum_congr (f g : QBody) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] QT.eqFm (f.sum N x) (g.sum N y) :=
  .andI (ZT.derive (ZB.toZ_sum_congr _ _ _ _ _ (.allImpI h.allImpOpen.andE₁)))
    (ZT.derive (ZB.toZ_sum_congr _ _ _ _ _ (.allImpI h.allImpOpen.andE₂)))

theorem product_congr (A A' B B' : QBody) (a b : ZT n) (N i i' j j' x x' y y' : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (A.cell (Syn.shift i) (var 0) (Syn.shift x))
        (A'.cell (Syn.shift i') (var 0) (Syn.shift x'))))
    (g : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (B.cell (var 0) (Syn.shift j) (Syn.shift y))
        (B'.cell (var 0) (Syn.shift j') (Syn.shift y')))) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b N i j x y) (product A' B' a b N i' j' x' y') := by
  refine sum_congr _ _ _ _ _ (.allImpI ?_)
  simp only [termArgs,Syn.shift,subst_args,subst_pairT]
  ipra_scope k sh Δ
  refine qt_trans (terms_at A B (liftZ a) (liftZ b) (sh i) (sh j) (sh x) (sh y) k)
    (qt_trans ?_ (qt_symm (terms_at A' B' (liftZ a) (liftZ b) (sh i') (sh j') (sh x') (sh y') k)))
  apply QT.derive (liftZ a) (liftZ b)
  rw [QT.toQ_mul,QT.toQ_mul]
  exact congrArg₂ (· * ·) (QT.toQ_eq (liftZ a) (liftZ b) h.allImpOpen)
    (QT.toQ_eq (liftZ a) (liftZ b) g.allImpOpen)

theorem product_left (A A' B : QBody) (a b : ZT n) (N i i' j x x' y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (A.cell (Syn.shift i) (var 0) (Syn.shift x))
        (A'.cell (Syn.shift i') (var 0) (Syn.shift x')))) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b N i j x y) (product A' B a b N i' j x' y) :=
  product_congr A A' B B a b N i i' j j x x' y y h (.allImpI qt_refl)

theorem product_right (A B B' : QBody) (a b : ZT n) (N i j j' x y y' : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (B.cell (var 0) (Syn.shift j) (Syn.shift y))
        (B'.cell (var 0) (Syn.shift j') (Syn.shift y')))) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b N i j x y) (product A B' a b N i j' x y') :=
  product_congr A A B B' a b N i i j j' x x y y' (.allImpI qt_refl) h

theorem product_flip (A B : QBody) (a b : ZT n) (N i j x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b N i j x y)
      (product B.transpose A.transpose a b N j i y x) := by
  refine sum_congr _ _ _ _ _ (.allImpI ?_)
  simp only [termArgs,Syn.shift,subst_args,subst_pairT]
  ipra_scope k sh Δ
  refine qt_trans (terms_at A B (liftZ a) (liftZ b) (sh i) (sh j) (sh x) (sh y) k)
    (qt_trans ?_ (qt_symm (terms_at B.transpose A.transpose (liftZ a) (liftZ b) (sh j) (sh i) (sh y) (sh x) k)))
  apply QT.derive (liftZ a) (liftZ b)
  rw [QT.toQ_mul,QT.toQ_mul,QT.toQ_eq _ _ (B.transpose_at k (sh j) (sh y)),
    QT.toQ_eq _ _ (A.transpose_at (sh i) k (sh x)),_root_.mul_comm]

#print axioms qt_refl
#print axioms qt_trans
#print axioms qt_symm
#print axioms sum_congr
#print axioms product_congr
#print axioms product_left
#print axioms product_right
#print axioms product_flip

end LeanProofs.IPRA.QBody
