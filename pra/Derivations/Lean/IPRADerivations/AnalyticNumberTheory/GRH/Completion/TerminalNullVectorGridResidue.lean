import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridPrecision

/-! Lowering the precision and cancelling the common power at an evaluation node. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq
  rem_of_balanced_add rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lower {p K k a b : PTm n} (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (h : Γ ⊢[PRAAx] le k K)
    (e : Γ ⊢[PRAAx] rem a (pw p K) ≐ rem b (pw p K)) :
    Γ ⊢[PRAAx] rem a (pw p k) ≐ rem b (pw p k) := by
  have factor := (congrAp2 powF (eq_add_of_le h) (.eqRefl p)).eqTrans (pw_add p k (monus K k))
  have aux := Division.rem_rem_of_mul (Γ := Γ) (x := a) (Common.pos_pw hp k)
    (Common.pos_pw hp K) factor
  exact aux.eqSymm.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans
    (Division.rem_rem_of_mul (Common.pos_pw hp k) (Common.pos_pw hp K) factor))

theorem cancel_weight {p t i a b : PTm n} (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (e : Γ ⊢[PRAAx] rem (a * pw p (t*i)) (pw p (t * succ i)) ≐
      rem (b * pw p (t*i)) (pw p (t * succ i))) :
    Γ ⊢[PRAAx] rem a (pw p t) ≐ rem b (pw p t) := by
  have h := eq_add_quo_of_rem_eq (Common.pos_pw hp _) e
  have split : Γ ⊢[PRAAx] pw p (t * succ i) ≐ pw p (t*i) * pw p t :=
    (congrAp2 powF (mul_succ t i) (.eqRefl p)).eqTrans (pw_add _ _ _)
  let u := fun x => quo (x * pw p (t*i)) (pw p (t * succ i))
  refine rem_eq_of_eq (Common.pos_pw hp t) (k₁ := u b) (k₂ := u a)
    (Common.mul_cancel_eq (Common.pos_pw hp (t*i)) ?_)
  ipra_lc natEq h - 𝔞 (u b) * natEq split + 𝔞 (u a) * natEq split

#print axioms lower
#print axioms cancel_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
