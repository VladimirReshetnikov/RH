import IPRADerivations.Core.Division
import IPRADerivations.Core.OrderTactics

/-! # Bounds for quotients, remainders and rectangular indices -/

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

/-- Scaling both arguments, increasing the numerator and retaining
part of an additive allowance cannot decrease the quotient. -/
theorem quo_le_scaled_remainder (d D q t w f : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] le one q) (hf : Γ ⊢[PRAAx] le f w) :
    Γ ⊢[PRAAx] le (quo d D) (monus (quo (q*d+t) (q*D)+w) f) := by
  have e := Division.quo_mul_mul (Γ := Γ) (x := d) (Common.pos_of_one_le hd) (Common.pos_of_one_le hq)
  have pos := Common.pos_of_one_le (Common.one_le_mul _ _ hq hd)
  have sub := Division.quo_mono pos (le_add_right (q*d) t)
  have paid := le_trans (add_le_add_right f (le_congr e (.eqRefl _) sub)) (add_le_add_left _ hf)
  have cap := Common.le_add_monus (Γ := Γ) (quo (q*d+t) (q*D)+w) f
  exact le_of_add_le_add_right (le_congr (.eqRefl _) (add_comm _ _) (le_trans paid cap))

#print axioms quo_le_scaled_remainder
#print axioms rem_lt
#print axioms rectangle_bounds

end LeanProofs.IPRA.Foundations.DivisionBounds
