import IPRADerivations.Foundations.SignedDotProduct
import IPRADerivations.Foundations.SignedMatrixProduct

/-! # Moving a symmetric signed matrix across a dot product

The row index is the first field of the matrix parameter. The vector
parameter is separate, so the two vectors can use different codes. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.ZB

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def actionArgs (m p a : PTm n) := pairT m (pairT p a)
ipra_subst actionArgs [subst_pairT]

private theorem shift_actionArgs (m p a : PTm n) :
    Syn.shift (actionArgs m p a) = actionArgs (Syn.shift m) (Syn.shift p) (Syn.shift a) := by
  simp only [actionArgs,shift_pairT]

def action (R x : ZB) : ZB :=
  bundle (k := 2) (dot R x (var 1) (pairT (var 0) (var 2)) (var 3))

theorem action_at (R x : ZB) (m p a i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((action R x).val i (actionArgs m p a))
      (dot R x m (pairT i p) a) := by
  have h := bundle_at (Γ := Γ) (k := 2)
    (dot R x (var 1) (pairT (var 0) (var 2)) (var 3)) i ![m,p,a]
  rw [subst_dot,subst_pairT] at h
  exact h

def symmetric (R : ZB) (m p : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      ZT.eq (R.val (var 0) (pairT (var 1) (Syn.shift (Syn.shift p))))
        (R.val (var 1) (pairT (var 0) (Syn.shift (Syn.shift p))))))

ipra_subst symmetric [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,subst_val,subst_pairT]

private def cell (R x y : ZB) : ZB :=
  bundle (k := 3) (x.val (var 1) (var 3) *
    (R.val (var 0) (pairT (var 1) (var 2)) * y.val (var 0) (var 4)))

private theorem cell_at (R x y : ZB) (i j p a b : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((cell R x y).val j (pairT i (pairT p (pairT a b))))
      (x.val i a * (R.val j (pairT i p) * y.val j b)) := by
  have h := bundle_at (Γ := Γ) (k := 3) (x.val (var 1) (var 3) *
    (R.val (var 0) (pairT (var 1) (var 2)) * y.val (var 0) (var 4))) j ![i,p,a,b]
  simp only [ZT.subst_mul,subst_val,subst_pairT] at h
  exact h

private theorem cell_sum (R x y : ZB) (i m p a b : PTm n) :
    ZT.toZ Γ ((cell R x y).sum m (pairT i (pairT p (pairT a b)))) =
      ZT.toZ Γ (x.val i a) * ZT.toZ Γ (dot R y m (pairT i p) b) := by
  unfold dot
  refine toZ_sum_scale _ _ _ _ _ _ (.allImpI ?_)
  simp only [shift_pairT,subst_val]
  apply ZT.derive
  rw [ZT.toZ_eq (cell_at _ _ _ _ _ _ _ _)]
  simp only [ZT.toZ_mul]
  rw [ZT.toZ_eq (dot_at _ _ _ _ _),ZT.toZ_mul]
  rfl

theorem dot_action (R x y : ZB) (m p a b : PTm n)
    (h : Γ ⊢[PRAAx] symmetric R m p) :
    Γ ⊢[PRAAx] ZT.eq (dot x (action R y) m a (actionArgs m p b))
      (dot (action R x) y m (actionArgs m p a) b) := by
  refine sum_exchange (dotBody x (action R y)) (cell R x y)
    (dotBody (action R x) y) (cell R y x) m m
    (pairT a (actionArgs m p b)) (pairT p (pairT a b))
    (pairT (actionArgs m p a) b) (pairT p (pairT b a))
    (.allImpI ?_) (.allImpI ?_) (.allImpI (.allImpI ?_))
  · simp only [shift_actionArgs,shift_pairT]
    apply ZT.derive
    rw [ZT.toZ_eq (dot_at _ _ _ _ _),ZT.toZ_mul,ZT.toZ_eq (action_at _ _ _ _ _ _),cell_sum]
  · simp only [shift_actionArgs,shift_pairT]
    apply ZT.derive
    rw [ZT.toZ_eq (dot_at _ _ _ _ _),ZT.toZ_mul,ZT.toZ_eq (action_at _ _ _ _ _ _),cell_sum,
      _root_.mul_comm]
  · unfold symmetric at h
    simp only [shift_pairT]
    apply ZT.derive
    rw [ZT.toZ_eq (cell_at _ _ _ _ _ _ _ _),ZT.toZ_eq (cell_at _ _ _ _ _ _ _ _)]
    simp only [ZT.toZ_mul]
    rw [ZT.toZ_eq h.allImpOpen.allImpOpen]
    ring

#print axioms subst_actionArgs
#print axioms action_at
#print axioms subst_symmetric
#print axioms dot_action

end LeanProofs.IPRA.ZB
