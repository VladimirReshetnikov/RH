import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Core.InductTactics

/-! # Equality of signed sums with different multipliers -/

set_option autoImplicit false

namespace LeanProofs.IPRA

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ZB3.subst_val {m : ℕ} (σ : Fin n → PTm m) (A : ZB3) (i j x : PTm n) :
    (A.val i j x).subst σ = A.val (Syn.subst σ i) (Syn.subst σ j) (Syn.subst σ x) := by
  simp only [ZB3.val,ZT.subst,subst_inst3]

theorem ZB.scaled_sum_eq (a b : ZB) (K H : ZT n) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (K.subst (fun i => var i.succ) * a.val (var 0) (Syn.shift x))
        (H.subst (fun i => var i.succ) * b.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (K * a.sum N x) (H * b.sum N y) := by
  ipra_induct_upto N using [ZT.subst_eq,ZT.subst_mul,ZB.subst_sum]
  · apply ZT.derive
    simp [ZB.toZ_sum_zero]
  ipra_step [ih,hj] using [ZT.subst_eq,ZT.subst_mul,ZB.subst_sum]
  have e := ZT.toZ_eq (h.allOpen.wk.wk.impE hj)
  have a := ZT.toZ_eq ih
  apply ZT.derive
  simp only [ZT.toZ_mul,ZB.toZ_sum_succ,_root_.mul_add] at e a ⊢
  exact congrArg₂ (· + ·) a e

#print axioms ZB.scaled_sum_eq

end LeanProofs.IPRA
