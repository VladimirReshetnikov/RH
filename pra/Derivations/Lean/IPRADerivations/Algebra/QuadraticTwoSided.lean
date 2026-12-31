import IPRADerivations.Algebra.QuadraticMatrixProduct

/-! # Two-sided multiplication of quadratic matrices

Compute A (X B) by bounded sums. If every row of X passes the
principal test, every coefficient of A (X B) passes it too. The
argument needs no inverse matrix or hypothesis on the norm. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (products_at image_of_products image_test principalBit column_test test_congr test liftQ liftZ subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twoSided (A X B : QBody) (a b : ZT n) (M N i j x y z : PTm n) :=
  product A (X.mul B) a b M i j x (mulArgs a b N y z)

/-- Identify each summand of the outer product, including the inner sum. -/
theorem outer_term (A X B : QBody) (a b : ZT n) (N i j x y z k : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((terms A (X.mul B)).val k (termArgs a b i j x (mulArgs a b N y z)))
      (QT.mul a b (A.cell i k x) (product X B a b N k j y z)) := by
  apply QT.derive a b
  refine (QT.toQ_eq a b (terms_at A (X.mul B) a b i j x _ k)).trans ?_
  rw [QT.toQ_mul,QT.toQ_mul]
  exact congrArg (QT.toQ Γ a b (A.cell i k x) * ·) (QT.toQ_eq a b (X.mul_at B a b N k j y z))

theorem right_test (X B : QBody) (a b : ZT n) (η : QT n) (K N i j y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] le one (principalBit X.re X.im a b η K N (pairT i y))) :
    Γ ⊢[PRAAx] test a b η (product X B a b N i j y z) K := by
  have c := image_of_products (Γ := Γ) X.re X.im B.transpose.re B.transpose.im
    (terms X B).re (terms X B).im a b N (pairT i y) (pairT j z) (termArgs a b i j y z) (by
      refine .allImpI ?_
      simp only [termArgs,Syn.shift,subst_args,subst_pairT]
      ipra_scope k sh Δ
      have t := products_at (Γ := Δ) B.transpose.re B.transpose.im X.re X.im
        (liftZ a) (liftZ b) (pairT (sh j) (sh z)) (pairT (sh i) (sh y)) k
      apply QT.derive (liftZ a) (liftZ b)
      refine (QT.toQ_eq _ _ t).trans ?_
      rw [QT.toQ_mul,QT.toQ_mul]
      exact _root_.mul_comm _ _)
  exact (test_congr _ _ _ _ _ _ hk c).iffMp
    (image_test X.re X.im B.transpose.re B.transpose.im a b η K N _ _ hk h)

def principalRows (X : QBody) (a b : ZT n) (η : QT n) (K M N y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    le one (principalBit X.re X.im (liftZ a) (liftZ b) (liftQ η) (Syn.shift K)
      (Syn.shift N) (pairT (var 0) (Syn.shift y))))

theorem two_sided_test (A X B : QBody) (a b : ZT n) (η : QT n) (K M N i j x y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] principalRows X a b η K M N y) :
    Γ ⊢[PRAAx] test a b η (twoSided A X B a b M N i j x y z) K := by
  refine product_test A (X.mul B) a b η K M i j x _ hk ?_
  refine (column_test _ _ _ _ _ _ _ _ hk).iffMpr (.allImpI ?_)
  simp only [Syn.shift,subst_pairT,mulArgs,subst_args]
  ipra_scope k sh Δ
  have pos : Δ ⊢[PRAAx] le one (sh K) := (Order.shift_one_le hk).wk
  have e := (X.mul B).transpose_at (Γ := Δ) k (sh j) (mulArgs (liftZ a) (liftZ b) (sh N) (sh y) (sh z))
  have d := X.mul_at (Γ := Δ) B (liftZ a) (liftZ b) (sh N) k (sh j) (sh y) (sh z)
  exact (test_congr _ _ _ _ _ _ pos e).iffMpr ((test_congr _ _ _ _ _ _ pos d).iffMpr
    (right_test X B _ _ _ _ _ _ _ _ _ pos h.allImpOpen))

#print axioms outer_term
#print axioms right_test
#print axioms two_sided_test

end LeanProofs.IPRA.QBody
