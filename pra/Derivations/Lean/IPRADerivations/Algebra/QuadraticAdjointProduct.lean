import IPRADerivations.Algebra.QuadraticConjugateTranspose
import IPRADerivations.Foundations.SignedSumDifference

/-! # Adjoint of a rectangular product over a quadratic order

Conjugation commutes with bounded sums and reverses the scalar
factors. The inner dimension can be any term, including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open LeanProofs.IPRA.Foundations.SignedSumDifference (sum_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_conj (f g : QBody) (b : ZT n) (M x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      QT.eqFm (QT.conj (liftZ b) (f.val (var 0) (Syn.shift x)))
        (g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] QT.eqFm (QT.conj b (f.sum M x)) (g.sum M y) := by
  refine .andI ?_ (ZT.derive (ZB.toZ_sum_congr (-f.im) g.im x y M (.allImpI h.allImpOpen.andE₂)))
  apply ZT.derive
  simp only [QT.conj,sum,ZT.toZ_add,ZT.toZ_mul]
  exact (sum_step g.re f.re f.im M y x x b (.allImpI (ZT.eq_symm h.allImpOpen.andE₁))).symm

theorem product_adjoint (A B : QBody) (a b : ZT n) (M i j x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (QT.conj b (product A B a b M i j x y))
      (product (conjugateTranspose B) (conjugateTranspose A) a b M j i (conjArgs b y) (conjArgs b x)) := by
  refine sum_conj _ _ _ _ _ _ (.allImpI ?_)
  simp only [termArgs,conjArgs,Syn.shift,subst_args,subst_pairT]
  ipra_scope k sh Δ
  let c := liftZ a
  let d := liftZ b
  have t := terms_at (Γ := Δ) A B c d (sh i) (sh j) (sh x) (sh y) k
  have u := terms_at (Γ := Δ) (conjugateTranspose B) (conjugateTranspose A) c d
    (sh j) (sh i) (conjArgs d (sh y)) (conjArgs d (sh x)) k
  apply QT.derive c d
  rw [QT.toQ_conj]
  refine (congrArg star (QT.toQ_eq c d t)).trans (Eq.trans ?_ (QT.toQ_eq c d u).symm)
  rw [QT.toQ_mul,star_mul,QT.toQ_mul,
    QT.toQ_eq _ _ (conjugate_transpose_at B d k (sh j) (sh y)),
    QT.toQ_eq _ _ (conjugate_transpose_at A d (sh i) k (sh x)),QT.toQ_conj,QT.toQ_conj]

theorem adjoint_mul_at (A B : QBody) (a b : ZT n) (M i j x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm
      ((conjugateTranspose (A.mul B)).cell j i (conjArgs b (mulArgs a b M x y)))
      (((conjugateTranspose B).mul (conjugateTranspose A)).cell j i
        (mulArgs a b M (conjArgs b y) (conjArgs b x))) := by
  refine qt_trans (conjugate_transpose_at _ _ _ _ _)
    (qt_trans ?_ (qt_trans (product_adjoint A B a b M i j x y)
      (qt_symm (mul_at _ _ _ _ _ _ _ _ _))))
  apply QT.derive a b
  rw [QT.toQ_conj,QT.toQ_conj,QT.toQ_eq _ _ (mul_at A B a b M i j x y)]

#print axioms sum_conj
#print axioms product_adjoint
#print axioms adjoint_mul_at

end LeanProofs.IPRA.QBody
