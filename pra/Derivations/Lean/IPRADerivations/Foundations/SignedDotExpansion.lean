import IPRADerivations.Foundations.SignedSymmetricAction
import IPRADerivations.Foundations.SignedSumDifference

/-! # Weighted expansions and families of signed matrix pairings -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.ZB

open_ipra
open Foundations.SignedSumDifference

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Sum a three-term expansion against arbitrary signed weights. -/
theorem dot_expansion (w a b c f : ZB) (N z x y t u : PTm n) (e : ZT n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift u))
        (a.val (var 0) (Syn.shift x) + b.val (var 0) (Syn.shift y) +
          (e.subst fun i => var i.succ) * c.val (var 0) (Syn.shift t)))) :
    Γ ⊢[PRAAx] ZT.eq (dot w f N z u)
      (dot w a N z x + dot w b N z y + e * dot w c N z t) := by
  have s := sum_step (Γ := Γ) (difference (dotBody w f) (dotBody w a))
    (dotBody w b) (dotBody w c) N (pairT (pairT z u) (pairT z x)) (pairT z y) (pairT z t) e (by
      refine .allImpI ?_
      simp only [shift_pairT]
      apply ZT.derive
      rw [value, ZT.toZ_add, ZT.toZ_mul]
      simp only [ZT.toZ_eq (dot_at _ _ _ _ _), ZT.toZ_mul]
      rw [ZT.toZ_eq h.allImpOpen, ZT.toZ_add, ZT.toZ_add, ZT.toZ_mul]
      ring)
  rw [total] at s
  apply ZT.derive
  rw [ZT.toZ_add, ZT.toZ_add, ZT.toZ_mul, _root_.add_assoc]
  exact sub_eq_iff_eq_add'.mp s

def rowPairArgs (N p x y : PTm n) := pairT N (pairT p (pairT x y))
ipra_subst rowPairArgs [subst_pairT]

private def rowPairBody (R f g : ZB) : ZT 5 :=
  dot (action R f) g (var 1)
    (actionArgs (var 1) (var 2) (pairT (var 0) (var 3))) (pairT (var 0) (var 4))

/-- Pair the corresponding vectors of two indexed families after applying
the fixed matrix to the first vector. -/
def rowPair (R f g : ZB) : ZB := bundle (k := 3) (rowPairBody R f g)

theorem row_pair_at (R f g : ZB) (N p x y j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((rowPair R f g).val j (rowPairArgs N p x y))
      (dot (action R f) g N (actionArgs N p (pairT j x)) (pairT j y)) := by
  have h := bundle_at (Γ := Γ) (k := 3) (rowPairBody R f g) j ![N,p,x,y]
  simp only [rowPairBody, subst_dot, subst_actionArgs, subst_pairT] at h
  exact h

#print axioms dot_expansion
#print axioms subst_rowPairArgs
#print axioms row_pair_at

end LeanProofs.IPRA.ZB
