import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonAdjugateAction

/-! # Transporting linear identities through the Newton adjugate

Only unit indices need to satisfy the identity. Each function may
use its own translation and parameter. In particular, the coefficients
are independent of the modulus in the later congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (signedEntry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem linear_term (f g h : ZB) (N e s u v w x y z : PTm n) (A B C : ZT n)
    (rel : Γ ⊢[PRAAx] (gcd s N ≐ one) ⟶
      ZT.eq (A * f.val (rem (s*u) N) x)
        (B * g.val (rem (s*v) N) y + C * h.val (rem (s*w) N) z)) :
    Γ ⊢[PRAAx] ZT.eq (A * (actionBody f).val s (actionData N e u x))
      (B * (actionBody g).val s (actionData N e v y) +
        C * (actionBody h).val s (actionData N e w z)) := by
  let d := A * f.val (rem (s*u) N) x - (B * g.val (rem (s*v) N) y + C * h.val (rem (s*w) N) z)
  have cancel : Γ ⊢[PRAAx] ZT.eq (masked N e s * d) (ZT.ofNat zero) := by
    ipra_cases (eq_or_ne (gcd s N) one) as [us,off] with [rel]
    · ipra_zlc [d] ZT.toZ _ (masked N e s) * rel.impE us
    · ipra_lc [masked] ZT.toZ _ (signedEntry (matrix N e) N one s) * ZT.toZ _ d *
        natEq (eqb_of_ne off)
  ipra_zlc [d] ZT.toZ Γ A * action_at (Γ := Γ) f N e u x s -
    ZT.toZ Γ B * action_at (Γ := Γ) g N e v y s -
    ZT.toZ Γ C * action_at (Γ := Γ) h N e w z s + cancel

theorem action_linear (f g h : ZB) (N e u v w x y z : PTm n) (A B C : ZT n)
    (rel : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (gcd (var 0) (Syn.shift N) ≐ one) ⟶
      ZT.eq ((A.subst fun i => var i.succ) * f.val (rem (var 0*Syn.shift u) (Syn.shift N)) (Syn.shift x))
        ((B.subst fun i => var i.succ) * g.val (rem (var 0*Syn.shift v) (Syn.shift N)) (Syn.shift y) +
          (C.subst fun i => var i.succ) * h.val (rem (var 0*Syn.shift w) (Syn.shift N)) (Syn.shift z)))) :
    Γ ⊢[PRAAx] ZT.eq (A * action f N e u x) (B * action g N e v y + C * action h N e w z) := by
  refine ZB.sum_linear (actionBody f) (actionBody g) (actionBody h) N (actionData N e u x)
    (actionData N e v y) (actionData N e w z) A B C (.allI (.impI ?_))
  simp only [Syn.shift,subst_actionData]
  exact linear_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rel.allOpen.wk.impE Prf.hyp0)

#print axioms action_linear

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
