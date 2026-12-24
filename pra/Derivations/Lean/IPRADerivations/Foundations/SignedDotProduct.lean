import IPRADerivations.Foundations.SignedTupleSum

/-! # Signed dot products over a finite interval

Each factor takes its own parameter. A linear identity may hold only
after multiplication by a common weight, for instance when that weight
vanishes outside the indices where the identity is known. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.ZB

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dotBody (f g : ZB) : ZB :=
  bundle (k := 1) (f.val (var 0) (var 1) * g.val (var 0) (var 2))

def dot (f g : ZB) (N x y : PTm n) := (dotBody f g).sum N (pairT x y)
ipra_subst dot [subst_sum,subst_pairT]

theorem dot_at (f g : ZB) (x y i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((dotBody f g).val i (pairT x y)) (f.val i x * g.val i y) := by
  have h := bundle_at (Γ := Γ) (k := 1)
    (f.val (var 0) (var 1) * g.val (var 0) (var 2)) i ![x,y]
  rw [ZT.subst_mul,subst_val,subst_val] at h
  exact h

theorem dot_congr (a b c d : ZB) (N x y z w : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (a.val (var 0) (Syn.shift x) * b.val (var 0) (Syn.shift y))
        (c.val (var 0) (Syn.shift z) * d.val (var 0) (Syn.shift w)))) :
    Γ ⊢[PRAAx] ZT.eq (dot a b N x y) (dot c d N z w) := by
  apply ZT.derive
  refine toZ_sum_congr (dotBody a b) (dotBody c d) (pairT x y) (pairT z w) N (.allImpI ?_)
  rw [shift_pairT,shift_pairT]
  apply ZT.derive
  rw [ZT.toZ_eq (dot_at _ _ _ _ _),ZT.toZ_eq (dot_at _ _ _ _ _)]
  exact ZT.toZ_eq h.allImpOpen

theorem dot_linear (a b c y : ZB) (N x z u w : PTm n) (A B C : ZT n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq ((A.subst fun i => var i.succ) * a.val (var 0) (Syn.shift x) * y.val (var 0) (Syn.shift w))
        ((B.subst fun i => var i.succ) * b.val (var 0) (Syn.shift z) * y.val (var 0) (Syn.shift w) +
          (C.subst fun i => var i.succ) * c.val (var 0) (Syn.shift u) * y.val (var 0) (Syn.shift w)))) :
    Γ ⊢[PRAAx] ZT.eq (A * dot a y N x w) (B * dot b y N z w + C * dot c y N u w) := by
  refine sum_linear (dotBody a y) (dotBody b y) (dotBody c y) N
    (pairT x w) (pairT z w) (pairT u w) A B C (.allImpI ?_)
  rw [shift_pairT,shift_pairT,shift_pairT]
  apply ZT.derive
  simp only [ZT.toZ_add,ZT.toZ_mul]
  rw [ZT.toZ_eq (dot_at _ _ _ _ _),ZT.toZ_eq (dot_at _ _ _ _ _),ZT.toZ_eq (dot_at _ _ _ _ _)]
  simpa only [ZT.toZ_add,ZT.toZ_mul,_root_.mul_assoc] using ZT.toZ_eq h.allImpOpen

#print axioms subst_dot
#print axioms dot_at
#print axioms dot_congr
#print axioms dot_linear

end LeanProofs.IPRA.ZB
