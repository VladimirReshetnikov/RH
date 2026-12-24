import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Header
import IPRADerivations.Core.OrderCertificates

/-! # Strict bounds from two consecutive ratios of a moment sequence

The triples (a₀,a₁,a₂) and (x,y,z) are numerators at indices 0 and i
over the same denominator E. The separate scalar S/D need not have
that denominator. Only the two relevant ratio comparisons are needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.MomentRatios

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {a₀ a₁ a₂ x y z S D E : PTm n}

/-- Transport a strict comparison of fractions along a weak one. -/
theorem strict_of_ratio {A B L R : PTm n} (hx : Γ ⊢[PRAAx] le one x)
    (ratio : Γ ⊢[PRAAx] le (B*x) (A*y)) (seed : Γ ⊢[PRAAx] lt (L*A) (R*B)) :
    Γ ⊢[PRAAx] lt (L*x) (R*y) := by
  apply Order.lt_of_mul_lt_mul_left (c := A)
  ipra_le 𝔞 x * sl seed + sl hx + 𝔞 R * sl ratio

/-- Compose the two adjacent comparisons to span two indices. -/
theorem two_steps (ha : Γ ⊢[PRAAx] le one a₁)
    (xy : Γ ⊢[PRAAx] le (a₁*x) (a₀*y)) (yz : Γ ⊢[PRAAx] le (a₂*y) (a₁*z)) :
    Γ ⊢[PRAAx] le (a₂*x) (a₀*z) := by
  apply Common.mul_cancel_le ha
  ipra_le 𝔞 a₂ * sl xy + 𝔞 a₀ * sl yz

/-- For 16cᵢ = (x + 2y + z)/E, propagate (S/D)(x/E) < 4cᵢ. -/
theorem even_strict (ha : Γ ⊢[PRAAx] le one a₁) (hx : Γ ⊢[PRAAx] le one x)
    (xy : Γ ⊢[PRAAx] le (a₁*x) (a₀*y)) (yz : Γ ⊢[PRAAx] le (a₂*y) (a₁*z))
    (seed : Γ ⊢[PRAAx] lt (num 4*S*a₀) (D*(a₀+two*a₁+a₂))) :
    Γ ⊢[PRAAx] lt (num 4*S*x) (D*(x+two*y+z)) := by
  refine strict_of_ratio hx ?_ seed
  ipra_le 2 * sl xy + sl (two_steps ha xy yz)

/-- For 4bᵢ₊₁ = (y + z)/E, propagate (a₀/E)(y/E) < 4bᵢ₊₁. -/
theorem odd_strict (hy : Γ ⊢[PRAAx] le one y)
    (yz : Γ ⊢[PRAAx] le (a₂*y) (a₁*z))
    (seed : Γ ⊢[PRAAx] lt (a₀*a₁) (E*(a₁+a₂))) :
    Γ ⊢[PRAAx] lt (a₀*y) (E*(y+z)) := by
  refine strict_of_ratio hy ?_ seed
  ipra_le sl yz

/-- The average of the two cross products is strictly below 4bᵢ₊₁. -/
theorem odd_average (hy : Γ ⊢[PRAAx] le one y)
    (xy : Γ ⊢[PRAAx] le (a₁*x) (a₀*y)) (yz : Γ ⊢[PRAAx] le (a₂*y) (a₁*z))
    (seed : Γ ⊢[PRAAx] lt (a₀*a₁) (E*(a₁+a₂))) :
    Γ ⊢[PRAAx] lt (a₁*x + a₀*y) (two * (E*(y+z))) := by
  ipra_le sl xy + 2 * sl (odd_strict hy yz seed) + 1

#print axioms strict_of_ratio
#print axioms two_steps
#print axioms even_strict
#print axioms odd_strict
#print axioms odd_average

end LeanProofs.IPRA.Analysis.MomentRatios
