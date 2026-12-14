import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics

/-! # Equality and bounds for the coordinates of a flattened array index -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.QuotientCoordinates

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem bounds (Q w u : PTm n) (hu : Γ ⊢[PRAAx] lt u (Q*w)) :
    Γ ⊢[PRAAx] lt (quo u w) Q ⋏ lt (rem u w) w := by
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hu))
  exact .andI (Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hu))
    (div_mod_at pos).andE₂

theorem eq_of_quo_rem_eq (u v w : PTm n) (hw : Γ ⊢[PRAAx] le one w)
    (hq : Γ ⊢[PRAAx] quo u w ≐ quo v w) (hr : Γ ⊢[PRAAx] rem u w ≐ rem v w) :
    Γ ⊢[PRAAx] u ≐ v := by
  have pos := Common.pos_of_one_le hw
  exact (div_mod_at (x := u) pos).andE₁.eqTrans
    ((congrAdd (congrMul (.eqRefl _) hq) hr).eqTrans (div_mod_at (x := v) pos).andE₁.eqSymm)

theorem ne_of_quo_ne (u v w : PTm n) (h : Γ ⊢[PRAAx] neg (quo u w ≐ quo v w)) :
    Γ ⊢[PRAAx] neg (u ≐ v) :=
  .impI (h.wk.impE (congrAp2 quoF Prf.hyp0 (.eqRefl _)))

theorem ne_of_rem_ne (u v w : PTm n) (h : Γ ⊢[PRAAx] neg (rem u w ≐ rem v w)) :
    Γ ⊢[PRAAx] neg (u ≐ v) :=
  .impI (h.wk.impE (congrAp2 remF Prf.hyp0 (.eqRefl _)))

theorem quo_ne_or_rem_ne (u v w : PTm n) (hw : Γ ⊢[PRAAx] le one w)
    (h : Γ ⊢[PRAAx] neg (u ≐ v)) :
    Γ ⊢[PRAAx] neg (quo u w ≐ quo v w) ⋎ neg (rem u w ≐ rem v w) := by
  ipra_cases (eq_or_ne (quo u w) (quo v w)) as [same,diff] with [hw,h]
  · exact .orI₂ (.impI (h.wk.impE (eq_of_quo_rem_eq _ _ _ hw.wk same.wk Prf.hyp0)))
  · exact .orI₁ diff

#print axioms bounds
#print axioms eq_of_quo_rem_eq
#print axioms ne_of_quo_ne
#print axioms ne_of_rem_ne
#print axioms quo_ne_or_rem_ne

end LeanProofs.IPRA.Foundations.QuotientCoordinates
