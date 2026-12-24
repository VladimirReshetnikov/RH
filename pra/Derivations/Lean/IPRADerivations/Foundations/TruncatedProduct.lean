import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.CommonLemmas

/-! # Controlling a product by a truncated sum

The invariant at budget b is P K b ≤ R h + P c. Here P includes
the numerator of the product, R includes its denominator, h counts
the retained mass, and c is the cumulative charge for the cutoff.
A new factor (d+e)/d consumes l units of budget each time it is used.
All inequalities are cleared of denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Foundations.TruncatedProduct

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P R d e K b l c x u w h : PTm n}

local notation "𝔟" t:max => Groth.ι (IPRA.Q.mk _ t)

/-- Combine the preceding row at b and the current row at b−l.
The cost x only has to cover e K l / d. -/
theorem advance (hd : Γ ⊢[PRAAx] le one d)
    (old : Γ ⊢[PRAAx] le (P * (K*b)) (R*u + P*c))
    (back : Γ ⊢[PRAAx] le (P*(d+e) * (K * monus b l)) (R*d*w + P*(d+e)*(c+x)))
    (split : Γ ⊢[PRAAx] le ((d+e)*u + e*w) ((d+e)*h))
    (cost : Γ ⊢[PRAAx] le (e*K*l) (d*x)) :
    Γ ⊢[PRAAx] le (P*(d+e) * (K*b)) (R*d*h + P*(d+e)*(c+x)) := by
  apply Common.mul_cancel_le (le_trans hd (le_add_right d e))
  have loss := Common.le_add_monus (Γ := Γ) b l
  ipra_le 𝔟 (d+e) * 𝔟 d * sl old + 𝔟 e * sl back + 𝔟 R * 𝔟 d * sl split +
    𝔟 P * 𝔟 (d+e) * (sl cost + 𝔟 e * 𝔟 K * sl loss)

/-- At the final cutoff a charge of at most half the budget leaves
at least half the mass. -/
theorem finish {Y : PTm n}
    (pos : Γ ⊢[PRAAx] le one R) (budget : Γ ⊢[PRAAx] le (two*c) R)
    (bound : Γ ⊢[PRAAx] le (P*R) (R*Y*h + P*c)) :
    Γ ⊢[PRAAx] le P (two*Y*h) := by
  apply Common.mul_cancel_le pos
  ipra_le 2 * sl bound + 𝔟 P * sl budget

#print axioms advance
#print axioms finish

end LeanProofs.IPRA.Foundations.TruncatedProduct
