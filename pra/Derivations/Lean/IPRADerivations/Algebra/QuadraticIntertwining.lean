import IPRADerivations.Algebra.QuadraticMatrixAssoc
import IPRADerivations.Algebra.QuadraticProductCongruence
import IPRADerivations.Foundations.SignedBinders

/-! # Composition of intertwining matrices over a quadratic order

If S A = A T and T B = B U, the rectangular product A B
intertwines S and U. The dimensions of the three operators vary
independently in the object theory. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def intertwiningEntry (S A T : QBody) (a b : ZT n) (M N s x t i j : PTm n) :=
  QT.eqFm (product S A a b M i j s x) (product A T a b N i j x t)

def intertwiningRow (S A T : QBody) (a b : ZT n) (M N s x t i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    intertwiningEntry S A T (liftZ a) (liftZ b) (Syn.shift M) (Syn.shift N)
      (Syn.shift s) (Syn.shift x) (Syn.shift t) (Syn.shift i) (var 0))

def intertwines (S A T : QBody) (a b : ZT n) (M N s x t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    intertwiningRow S A T (liftZ a) (liftZ b) (Syn.shift M) (Syn.shift N)
      (Syn.shift s) (Syn.shift x) (Syn.shift t) (var 0))

ipra_subst intertwiningEntry [QT.eqFm,product,sum,termArgs,ZT.subst_eq,ZB.subst_sum,
  subst_args,subst_pairT]
ipra_subst intertwiningRow [subst_intertwiningEntry,liftZ,ZT.subst_up_shift]
ipra_subst intertwines [subst_intertwiningRow,liftZ,ZT.subst_up_shift]

theorem intertwines_at (S A T : QBody) (a b : ZT n) (M N s x t i j : PTm n)
    (h : Γ ⊢[PRAAx] intertwines S A T a b M N s x t)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] QT.eqFm (product S A a b M i j s x) (product A T a b N i j x t) := by
  change Γ ⊢[PRAAx] intertwiningEntry S A T a b M N s x t i j
  ipra_elim h at i with [hi] using [intertwines,subst_intertwiningRow,liftZ,ZT.subst_inst_shift]
    at j with [hj] using [intertwiningRow,subst_intertwiningEntry,liftZ,ZT.subst_inst_shift]

theorem intertwines_mul_at (S A T B U : QBody) (a b : ZT n) (L M N s x t y u i j : PTm n)
    (h : Γ ⊢[PRAAx] intertwines S A T a b L M s x t)
    (g : Γ ⊢[PRAAx] intertwines T B U a b M N t y u)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] QT.eqFm (product S (A.mul B) a b L i j s (mulArgs a b M x y))
      (product (A.mul B) U a b N i j (mulArgs a b M x y) u) := by
  refine qt_trans (product_assoc S A B a b L M i j s x y)
    (qt_trans ?_ (qt_trans (qt_symm (product_assoc A T B a b M M i j x t y))
      (qt_trans ?_ (product_assoc A B U a b M N i j x y u))))
  · refine product_left _ _ _ _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [hk] with [h,hi] using [subst_intertwines,mulArgs,subst_args,subst_pairT]
    ipra_scope k sh Δ
    exact qt_trans (mul_at S A (liftZ a) (liftZ b) (sh L) (sh i) k (sh s) (sh x))
      (qt_trans (intertwines_at S A T _ _ _ _ _ _ _ _ _ h hi hk) (qt_symm (mul_at A T _ _ _ _ _ _ _)))
  · refine product_right _ _ _ _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [hk] with [g,hj] using [subst_intertwines,mulArgs,subst_args,subst_pairT]
    ipra_scope k sh Δ
    exact qt_trans (mul_at T B (liftZ a) (liftZ b) (sh M) k (sh j) (sh t) (sh y))
      (qt_trans (intertwines_at T B U _ _ _ _ _ _ _ _ _ g hk hj) (qt_symm (mul_at B U _ _ _ _ _ _ _)))

theorem intertwines_mul (S A T B U : QBody) (a b : ZT n) (L M N s x t y u : PTm n)
    (h : Γ ⊢[PRAAx] intertwines S A T a b L M s x t)
    (g : Γ ⊢[PRAAx] intertwines T B U a b M N t y u) :
    Γ ⊢[PRAAx] intertwines S (A.mul B) U a b L N s (mulArgs a b M x y) u := by
  unfold intertwines intertwiningRow
  ipra_enter [hi,hj] with [h,g] using [subst_intertwines,mulArgs,subst_args,subst_pairT]
  exact intertwines_mul_at S A T B U _ _ _ _ _ _ _ _ _ _ _ _ h g hi hj

#print axioms intertwines_at
#print axioms intertwines_mul_at
#print axioms intertwines_mul

end LeanProofs.IPRA.QBody
