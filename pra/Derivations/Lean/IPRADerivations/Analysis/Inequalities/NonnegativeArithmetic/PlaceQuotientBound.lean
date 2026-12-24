import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates

/-! # A lower bound from evaluating a unit times a quotient -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.PlaceQuotientBound

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The evaluation E detects the height v. Writing the detected element
as a product with a quotient of height z forces a lower bound on W. -/
theorem lower {Q v R E c D H I W Z h z : PTm n}
    (hq : Γ ⊢[PRAAx] le one Q) (hv : Γ ⊢[PRAAx] le one v)
    (low : Γ ⊢[PRAAx] le (R * v) E)
    (eq : Γ ⊢[PRAAx] Q ≐ c * R)
    (room : Γ ⊢[PRAAx] le (two * D * H * I) R)
    (prod : Γ ⊢[PRAAx] le (Q * E) (two * W * Z + Q * D * h * z))
    (small : Γ ⊢[PRAAx] le Z (c * Q * z))
    (cap : Γ ⊢[PRAAx] le h H)
    (inv : Γ ⊢[PRAAx] le z (I * v)) :
    Γ ⊢[PRAAx] le Q (two * two * c * c * I * W) := by
  have bound : Γ ⊢[PRAAx] le R (two * two * c * I * W) := by
    apply Common.mul_cancel_le (Common.one_le_mul Q v hq hv)
    ipra_le 2 * 𝔞 Q * sl low + 2 * sl prod + 4 * 𝔞 W * sl small +
      2 * 𝔞 (Q * D * z) * sl cap + (4 * 𝔞 (W * c * Q) + 2 * 𝔞 (Q * D * H)) * sl inv +
      𝔞 (Q * v) * sl room
  exact le_congr eq.eqSymm (by ipra_ring) (mul_le_mul_left c bound)

#print axioms lower

end LeanProofs.IPRA.Analysis.PlaceQuotientBound
