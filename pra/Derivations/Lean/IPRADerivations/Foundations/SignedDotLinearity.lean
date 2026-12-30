import IPRADerivations.Foundations.SignedDotProduct
import IPRADerivations.Core.SignedLinearCombination
import IPRADerivations.Core.InductTactics

/-! # Extending pointwise linear relations to signed dot products

All three families may have different parameter codes. Only the
entries in the summation interval have to satisfy the relation. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.ZB

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def combination (a b c : ZB) (N x y z : PTm n) (B C : ZT n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (a.val (var 0) (Syn.shift x))
      ((B.subst fun i => var i.succ) * b.val (var 0) (Syn.shift y) +
        (C.subst fun i => var i.succ) * c.val (var 0) (Syn.shift z)))

def multiple (a b : ZB) (N x y : PTm n) (B : ZT n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (a.val (var 0) (Syn.shift x))
      ((B.subst fun i => var i.succ) * b.val (var 0) (Syn.shift y)))

theorem dot_flip (a b : ZB) (N x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (dot a b N x y) (dot b a N y x) := by
  refine dot_congr _ _ _ _ _ _ _ _ _ (.allImpI ?_)
  apply ZT.derive
  simp only [ZT.toZ_mul,_root_.mul_comm]

theorem combination_dot (a b c d : ZB) (N x y z w : PTm n) (B C : ZT n)
    (h : Γ ⊢[PRAAx] combination a b c N x y z B C) :
    Γ ⊢[PRAAx] ZT.eq (dot a d N x w) (B * dot b d N y w + C * dot c d N z w) := by
  have s := dot_linear (Γ := Γ) a b c d N x y z w (ZT.ofNat one) B C (by
    refine .allImpI ?_
    simp only [ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]
    ipra_zlc ZT.toZ _ (d.val (var 0) (Syn.shift w)) * h.allImpOpen)
  ipra_zlc s

theorem dot_combination (a b c d : ZB) (N x y z w : PTm n) (B C : ZT n)
    (h : Γ ⊢[PRAAx] combination a b c N x y z B C) :
    Γ ⊢[PRAAx] ZT.eq (dot d a N w x) (B * dot d b N w y + C * dot d c N w z) := by
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_mul]
  rw [ZT.toZ_eq (dot_flip d a N w x),ZT.toZ_eq (dot_flip d b N w y),
    ZT.toZ_eq (dot_flip d c N w z)]
  simpa only [ZT.toZ_add,ZT.toZ_mul] using ZT.toZ_eq (combination_dot a b c d N x y z w B C h)

theorem multiple_dot (a b d : ZB) (N x y w : PTm n) (B : ZT n)
    (h : Γ ⊢[PRAAx] multiple a b N x y B) :
    Γ ⊢[PRAAx] ZT.eq (dot a d N x w) (B * dot b d N y w) := by
  have s := combination_dot (Γ := Γ) a b b d N x y y w B (ZT.ofNat zero) (by
    refine .allImpI ?_
    simp only [ZT.subst_ofNat,PTm.subst_zero]
    ipra_zlc h.allImpOpen)
  ipra_zlc s

theorem dot_multiple (a b d : ZB) (N x y w : PTm n) (B : ZT n)
    (h : Γ ⊢[PRAAx] multiple a b N x y B) :
    Γ ⊢[PRAAx] ZT.eq (dot d a N w x) (B * dot d b N w y) := by
  apply ZT.derive
  rw [ZT.toZ_eq (dot_flip d a N w x),ZT.toZ_eq (multiple_dot a b d N x y w B h),
    ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq (dot_flip b d N y w)]

#print axioms dot_flip
#print axioms combination_dot
#print axioms dot_combination
#print axioms multiple_dot
#print axioms dot_multiple

end LeanProofs.IPRA.ZB
