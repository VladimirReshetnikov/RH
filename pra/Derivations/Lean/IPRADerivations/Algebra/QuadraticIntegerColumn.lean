import IPRADerivations.Algebra.QuadraticAdjointProduct
import IPRADerivations.Foundations.SignedSymmetricAction

/-! # Integer matrices acting on quadratic columns

Embed a signed matrix as a scalar matrix over a quadratic order.
Its action on a column separates into the two signed matrix actions,
and the adjoint column conjugates both components of a paired dot product.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (entry pairDot liftZ subst_args)
open LeanProofs.IPRA.ZB (dotBody dot_at action actionArgs action_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integerMatrix (R : ZB) : QBody := ⟨R,0⟩

/-- The column is repeated at every column index. -/
def column (f g : ZB) := bundle (k := 1) (entry f g (var 1) (var 2))

theorem column_at (f g : ZB) (i j x : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((column f g).cell i j x) (entry f g i x) := by
  have e := bundle_at (Γ := Γ) (k := 1) (entry f g (var 1) (var 2)) j ![i,x]
  simp only [entry,ZB.subst_val] at e
  exact e

private theorem scalar_times (a b r : ZT n) {u v : QT n} (h : Γ ⊢[PRAAx] QT.eqFm u v) :
    Γ ⊢[PRAAx] QT.eqFm (QT.mul a b ⟨r,ZT.ofNat zero⟩ u) ⟨r*v.re,r*v.im⟩ := by
  refine .andI ?_ ?_
  · ipra_zlc [QT.mul] ZT.toZ Γ r * h.andE₁
  · ipra_zlc [QT.mul] ZT.toZ Γ r * h.andE₂

theorem integer_column (R f g : ZB) (a b : ZT n) (N i j p y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (product (integerMatrix R) (column f g) a b N i j p y)
      (entry (action R f) (action R g) i (actionArgs N p y)) := by
  let D : QBody := ⟨dotBody R f,dotBody R g⟩
  refine qt_trans (sum_congr (terms (integerMatrix R) (column f g)) D N
    (termArgs a b i j p y) (pairT (pairT i p) y) (.allImpI ?_))
    (qt_symm (.andI (action_at R f N p y i) (action_at R g N p y i)))
  simp only [Syn.shift,termArgs,subst_args,subst_pairT]
  ipra_scope k sh Δ
  have e := column_at (Γ := Δ) f g k (sh j) (sh y)
  refine qt_trans (terms_at _ _ (liftZ a) (liftZ b) _ _ _ _ k) ?_
  let u := pairT (sh i) (sh p)
  have t := scalar_times (liftZ a) (liftZ b) (R.val k u) e
  simp only [integerMatrix,cell,val,ZB.val_zero]
  exact qt_trans t (qt_symm (.andI (dot_at R f u (sh y) k) (dot_at R g u (sh y) k)))

theorem conjugate_column_at (f g : ZB) (b : ZT n) (i j x : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((conjugateTranspose (column f g)).cell j i (conjArgs b x))
      (QT.conj b (entry f g i x)) := by
  refine qt_trans (conjugate_transpose_at _ _ _ _ _) ?_
  apply QT.derive (ZT.ofNat zero) b
  rw [QT.toQ_conj,QT.toQ_conj,QT.toQ_eq _ _ (column_at f g i j x)]

private theorem weighted_conj (b r : ZT n) {u v z : QT n}
    (hu : Γ ⊢[PRAAx] QT.eqFm u ⟨v.re*r,v.im*r⟩) (hz : Γ ⊢[PRAAx] QT.eqFm z (QT.conj b v)) :
    Γ ⊢[PRAAx] QT.eqFm (QT.conj b u) ⟨z.re*r,z.im*r⟩ := by
  refine .andI ?_ ?_
  · ipra_zlc [QT.conj] hu.andE₁ + ZT.toZ Γ b * hu.andE₂ - ZT.toZ Γ r * hz.andE₁
  · ipra_zlc [QT.conj] -hu.andE₂ - ZT.toZ Γ r * hz.andE₂

theorem conjugate_dot (f g r : ZB) (b : ZT n) (N i x y : PTm n) :
    let C := conjugateTranspose (column f g)
    Γ ⊢[PRAAx] QT.eqFm (QT.conj b (pairDot f g r N x y))
      (pairDot C.re C.im r N (pairT i (conjArgs b x)) y) := by
  intro C
  refine sum_conj ⟨dotBody f r,dotBody g r⟩ ⟨dotBody C.re r,dotBody C.im r⟩
    b N (pairT x y) (pairT (pairT i (conjArgs b x)) y) (.allImpI ?_)
  simp only [Syn.shift,conjArgs,subst_pairT]
  ipra_scope k sh Δ
  let w := pairT (sh i) (conjArgs (liftZ b) (sh x))
  have h := conjugate_column_at (Γ := Δ) f g (liftZ b) k (sh i) (sh x)
  refine qt_trans (weighted_conj (liftZ b) (r.val k (sh y)) ?_ h)
    (qt_symm (.andI (dot_at C.re r w (sh y) k) (dot_at C.im r w (sh y) k)))
  exact .andI (dot_at f r (sh x) (sh y) k) (dot_at g r (sh x) (sh y) k)

#print axioms column_at
#print axioms integer_column
#print axioms conjugate_column_at
#print axioms conjugate_dot

end LeanProofs.IPRA.QBody
