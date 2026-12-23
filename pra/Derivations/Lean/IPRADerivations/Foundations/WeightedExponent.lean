import IPRADerivations.Foundations.LeastExponent
import IPRADerivations.Core.OrderCertificates

/-! # A weighted bound for the least covering exponent

Below L, the product of the base, L and the exponent is at most L³.
At or above L, the exponent is at most one, so only the actual
multiplicity of the weight needs to be covered. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.LeastExponent

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p L N w t u a Q B : PTm n}

theorem le_one_of_le_base (h : Γ ⊢[PRAAx] le L p) :
    Γ ⊢[PRAAx] le (leastExponent p L) one :=
  least_exponent_le p L one (le_congr (.eqRefl _) (pw_one p).eqSymm h)

theorem weighted_exponent (hp : Γ ⊢[PRAAx] le two p)
    (size : Γ ⊢[PRAAx] le (L*L*L) N)
    (weight : Γ ⊢[PRAAx] le (N*w) a)
    (large : Γ ⊢[PRAAx] le L p ⟶ le t u) :
    Γ ⊢[PRAAx] le (p*L*leastExponent p L*w*t) (a*t+p*L*w*u) := by
  ipra_rcases lt_or_le p L as small | big with [hp,size,weight,large]
  · have r := (least_exponent_found p L hp).andE₂
    have bound := le_trans (Common.mul_le_mul (mul_le_mul_right L (le_of_lt small)) r) size
    ipra_le 𝔞 (w*t)*sl bound + 𝔞 t*sl weight + 𝔞 (p*L*w*u)
  · have bound := Common.mul_le_mul (le_one_of_le_base big) (large.impE big)
    ipra_le 𝔞 (p*L*w)*sl bound + 𝔞 (a*t)

/-- Add a fixed overhead for each occurrence. The overhead only uses
the upper bound Q on the multiplicity. -/
theorem weighted_exponent_add (hp : Γ ⊢[PRAAx] le two p)
    (base : Γ ⊢[PRAAx] le p N) (size : Γ ⊢[PRAAx] le (L*L*L) N)
    (weight : Γ ⊢[PRAAx] le (N*w) a)
    (count : Γ ⊢[PRAAx] le t Q) (large : Γ ⊢[PRAAx] le L p ⟶ le t u) :
    Γ ⊢[PRAAx] le (p*L*leastExponent p L*(w+B)*t)
      (Q*(a+N*L*L*B)+p*L*w*u) := by
  have h := weighted_exponent hp size weight large
  have prod := Common.mul_le_mul (Common.mul_le_mul base (least_exponent_found p L hp).andE₂) count
  ipra_le sl h + 𝔞 a*sl count + 𝔞 (L*B)*sl prod

#print axioms le_one_of_le_base
#print axioms weighted_exponent
#print axioms weighted_exponent_add

end LeanProofs.IPRA.Foundations.LeastExponent
