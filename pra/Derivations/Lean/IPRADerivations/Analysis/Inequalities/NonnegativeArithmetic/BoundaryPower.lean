import IPRADerivations.Foundations.CloseExtrema
import IPRADerivations.Foundations.IntegerRoot

/-! # Power bounds for a discrepancy controlled by a radius

When the d-th power of the radius fits in v, a bound of order
R^(d−1) gives a saving of one power of v after raising to degree d. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.CloseExtrema (close)
open LeanProofs.IPRA.Foundations.IntegerRoot (root bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem boundary_power {d R v X H : PTm n}
    (radius : Γ ⊢[PRAAx] le (pw R d) v)
    (bound : Γ ⊢[PRAAx] le X (H * pw R (pred d))) :
    Γ ⊢[PRAAx] le (pw X d) (pw H d * pw v (pred d)) := by
  refine le_trans (pw_le_pw d bound) (le_congr ?_ (.eqRefl _)
    (mul_le_mul_left (pw H d) (pw_le_pw (pred d) radius)))
  ipra_pow_eq

theorem boundary_power_of_close {d v a b H : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] close (H * pw (root v d) (pred d)) a b) :
    Γ ⊢[PRAAx] le (pw (monus a b) d) (pw H d * pw v (pred d)) :=
  boundary_power (bounds v hd).andE₁ (Order.monus_le_of_le_add h.andE₁)

#print axioms boundary_power
#print axioms boundary_power_of_close

end LeanProofs.IPRA.Analysis
