import IPRADerivations.Core.Division
import IPRADerivations.Core.OrderTactics

/-! # Bounds for a remainder and the coordinates of a rectangular index -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.DivisionBounds

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rem_lt (x p : PTm n) (hp : Γ ⊢[PRAAx] le one p) : Γ ⊢[PRAAx] lt (rem x p) p :=
  (div_mod_at (x := x) (Common.pos_of_one_le hp)).andE₂

theorem rectangle_bounds (a b t : PTm n) (ht : Γ ⊢[PRAAx] lt t (a*b)) :
    Γ ⊢[PRAAx] lt (quo t b) a ⋏ lt (rem t b) b := by
  have pos := OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) ht)
  exact .andI (Division.quo_lt_of_lt_mul (Common.pos_of_one_le pos)
    (lt_congr (.eqRefl _) (mul_comm _ _) ht)) (rem_lt _ _ pos)

#print axioms rem_lt
#print axioms rectangle_bounds

end LeanProofs.IPRA.Foundations.DivisionBounds
