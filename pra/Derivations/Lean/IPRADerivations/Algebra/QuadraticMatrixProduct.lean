import IPRADerivations.Algebra.QuadraticImageSum
import IPRADerivations.Algebra.QuadraticRows

/-! # Rectangular matrix multiplication in a quadratic order

The summation length, the order coefficients in ω² = a + bω
and the two matrix parameters are all object-language inputs. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (args subst_args productsRe productsIm products_at image image_sum image_test test principalBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def termArgs (a b : ZT n) (i j x y : PTm n) :=
  args a b (pairT (pairT j y) (pairT i x))

def terms (A B : QBody) : QBody :=
  ⟨productsRe B.transpose.re B.transpose.im A.re A.im,
    productsIm B.transpose.re B.transpose.im A.re A.im⟩

theorem terms_at (A B : QBody) (a b : ZT n) (i j x y k : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((terms A B).val k (termArgs a b i j x y))
      (QT.mul a b (A.cell i k x) (B.cell k j y)) := by
  have h := products_at (Γ := Γ) B.transpose.re B.transpose.im A.re A.im a b (pairT j y) (pairT i x) k
  apply QT.derive a b
  refine (QT.toQ_eq a b h).trans ?_
  rw [QT.toQ_mul,QT.toQ_mul]
  exact congrArg (QT.toQ Γ a b (A.cell i k x) * ·) (QT.toQ_eq a b (B.transpose_at k j y))

def product (A B : QBody) (a b : ZT n) (N i j x y : PTm n) :=
  (terms A B).sum N (termArgs a b i j x y)

def mulArgs (a b : ZT n) (N x y : PTm n) := args a b (pairT N (pairT x y))

def mul (A B : QBody) : QBody :=
  bundle (k := 7) (product A B ⟨var 2,var 3⟩ ⟨var 4,var 5⟩ (var 6)
    (var 1) (var 0) (var 7) (var 8))

theorem mul_at (A B : QBody) (a b : ZT n) (N i j x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((A.mul B).cell i j (mulArgs a b N x y))
      (product A B a b N i j x y) := by
  have h := bundle_at (Γ := Γ) (k := 7) (product A B ⟨var 2,var 3⟩ ⟨var 4,var 5⟩
    (var 6) (var 1) (var 0) (var 7) (var 8)) j ![i,a.pos,a.neg,b.pos,b.neg,N,x,y]
  simp only [product,sum,ZB.subst_sum,termArgs,subst_args,subst_pairT] at h
  exact h

theorem product_image (A B : QBody) (a b : ZT n) (N i j x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b N i j x y)
      (image B.transpose.re B.transpose.im A.re A.im a b N (pairT j y) (pairT i x)) := by
  have h := image_sum (Γ := Γ) B.transpose.re B.transpose.im A.re A.im a b N (pairT j y) (pairT i x)
  exact .andI (ZT.eq_symm h.andE₁) (ZT.eq_symm h.andE₂)

theorem product_test (A B : QBody) (a b : ZT n) (η : QT n) (K N i j x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] le one (principalBit B.transpose.re B.transpose.im a b η K N (pairT j y))) :
    Γ ⊢[PRAAx] test a b η (product A B a b N i j x y) K :=
  (Algebra.QuadraticPrincipalIdeal.test_congr _ _ _ _ _ _ hk
    (product_image A B a b N i j x y)).iffMpr
    (image_test B.transpose.re B.transpose.im A.re A.im a b η K N (pairT j y) (pairT i x) hk h)

#print axioms product_test
#print axioms product_image
#print axioms terms_at
#print axioms mul_at

end LeanProofs.IPRA.QBody
