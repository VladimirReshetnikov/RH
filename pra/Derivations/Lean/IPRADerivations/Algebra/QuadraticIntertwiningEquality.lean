import IPRADerivations.Algebra.QuadraticIntertwining

/-! # Intertwining depends only on the entries of a matrix

A second program with the same entries on an M by N rectangle
obeys the same intertwining relation and gives the same entries
after multiplication on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def agreesEntry (A B : QBody) (x y i j : PTm n) :=
  QT.eqFm (A.cell i j x) (B.cell i j y)

def agreesRow (A B : QBody) (N x y i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    agreesEntry A B (Syn.shift x) (Syn.shift y) (Syn.shift i) (var 0))

def agrees (A B : QBody) (M N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    agreesRow A B (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst agreesEntry [QT.eqFm,cell,val,ZT.subst_eq,ZB.subst_val,subst_pairT]
ipra_subst agreesRow [subst_agreesEntry]
ipra_subst agrees [subst_agreesRow]

theorem agrees_at (A B : QBody) (M N x y i j : PTm n)
    (g : Γ ⊢[PRAAx] agrees A B M N x y)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] QT.eqFm (A.cell i j x) (B.cell i j y) := by
  change Γ ⊢[PRAAx] agreesEntry A B x y i j
  ipra_elim g at i with [hi] using [agrees,subst_agreesRow]
    at j with [hj] using [agreesRow,subst_agreesEntry]

theorem intertwines_of_agrees (S A B T : QBody) (a b : ZT n) (M N s x y t : PTm n)
    (h : Γ ⊢[PRAAx] intertwines S A T a b M N s x t)
    (g : Γ ⊢[PRAAx] agrees A B M N x y) :
    Γ ⊢[PRAAx] intertwines S B T a b M N s y t := by
  unfold intertwines intertwiningRow
  ipra_enter [hi,hj] with [h,g] using [subst_intertwines,subst_agrees]
  refine qt_trans (qt_symm ?_) (qt_trans (intertwines_at S A T _ _ _ _ _ _ _ _ _ h hi hj) ?_)
  · refine product_right _ _ _ _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [hk] with [g,hj] using [subst_agrees]
    exact agrees_at A B _ _ _ _ _ _ g hk hj
  · refine product_left _ _ _ _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [hk] with [g,hi] using [subst_agrees]
    exact agrees_at A B _ _ _ _ _ _ g hi hk

theorem two_sided_congr (A X Y B : QBody) (a b : ZT n) (M N i j r x y z : PTm n)
    (h : Γ ⊢[PRAAx] agrees X Y M N x y) :
    Γ ⊢[PRAAx] QT.eqFm (twoSided A X B a b M N i j r x z)
      (twoSided A Y B a b M N i j r y z) := by
  refine product_right A (X.mul B) (Y.mul B) a b M i j j r _ _ (.allImpI ?_)
  simp only [mulArgs,Syn.shift,subst_args,subst_pairT]
  ipra_scope k sh Δ
  refine qt_trans (mul_at X B (liftZ a) (liftZ b) (sh N) k (sh j) (sh x) (sh z))
    (qt_trans ?_ (qt_symm (mul_at Y B (liftZ a) (liftZ b) (sh N) k (sh j) (sh y) (sh z))))
  exact product_left _ _ _ _ _ _ _ _ _ _ _ _ (.allImpI h.allImpOpen.allImpOpen)

#print axioms two_sided_congr
#print axioms agrees_at
#print axioms intertwines_of_agrees

end LeanProofs.IPRA.QBody
