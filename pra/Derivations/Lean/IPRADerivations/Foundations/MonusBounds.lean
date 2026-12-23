import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Tactic

/-! # Lower bounds on truncated subtraction -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.MonusBounds

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem le_monus_of_add_le {a b c : PTm n} (h : Γ ⊢[PRAAx] le (a + c) b) :
    Γ ⊢[PRAAx] le a (monus b c) :=
  le_of_eq_add (d := monus b (a + c))
    (Common.monus_of_eq ((eq_add_of_le h).eqTrans (by ipra_ring)))

/-- The converse requires the subtrahend to fit. -/
theorem le_add_of_le_monus {a b c : PTm n}
    (hc : Γ ⊢[PRAAx] le c b) (ha : Γ ⊢[PRAAx] le a (monus b c)) :
    Γ ⊢[PRAAx] le (a + c) b :=
  le_congr (add_comm c a) (eq_add_of_le hc).eqSymm (add_le_add_left c ha)

#print axioms le_monus_of_add_le
#print axioms le_add_of_le_monus

end LeanProofs.IPRA.Foundations.MonusBounds
