import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Powers

/-! # Recovering the order of exponents for a fixed base -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.ExponentOrder

open_ipra

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem exponent_le {b x y : PTm k} (hb : Γ ⊢[PRAAx] le two b)
    (h : Γ ⊢[PRAAx] le (pw b x) (pw b y)) : Γ ⊢[PRAAx] le x y := by
  ipra_rcases lt_or_le y x as lt | le with [hb,h]
  · have pos := le_trans Common.one_le_two hb
    have step := le_trans (pw_le_pw_exp pos lt) h
    have e := Common.mul_cancel_le (pw_one_le pos y)
      (le_congr (pw_succ b y) (Common.mul_one_right _).eqSymm step)
    exact le_lt_absurd _ e hb
  exact le

theorem exponent_le_of_unit_le {a b : PTm k} (h : Γ ⊢[PRAAx] le (pw two a) (pw two b)) :
    Γ ⊢[PRAAx] le a b :=
  exponent_le (le_refl _) h

#print axioms exponent_le
#print axioms exponent_le_of_unit_le

end LeanProofs.IPRA.Foundations.ExponentOrder
