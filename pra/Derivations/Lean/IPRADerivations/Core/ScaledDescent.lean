import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.Parity
import IPRADerivations.Core.Header

/-! # Strict descent from a scaled bound on twice the next value -/

set_option autoImplicit false

namespace LeanProofs.IPRA.ScaledDescent

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem descend {a z x C D y F : PTm n}
    (step : Γ ⊢[PRAAx] le (two * C * a) (z + D * y))
    (hz : Γ ⊢[PRAAx] le z x) (hy : Γ ⊢[PRAAx] le y F)
    (large : Γ ⊢[PRAAx] lt (D * F) x) : Γ ⊢[PRAAx] lt (C * a) x := by
  have low := lt_of_le_of_lt (mul_le_mul_left D hy) large
  have h := lt_of_le_of_lt (le_trans step (add_le_add_right (D * y) hz))
    (Order.add_lt_add_left x low)
  exact Order.lt_of_mul_lt_mul_left (c := two)
    (lt_congr (mul_assoc two C a) (by ipra_ring) h)

theorem weaken {a x C : PTm n} (pos : Γ ⊢[PRAAx] le one C)
    (h : Γ ⊢[PRAAx] lt (C * a) x) : Γ ⊢[PRAAx] le a x :=
  le_trans (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a pos)) (le_of_lt h)

#print axioms descend
#print axioms weaken

end LeanProofs.IPRA.ScaledDescent
