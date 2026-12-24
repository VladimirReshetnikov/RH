import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates

/-! # Bounding the inverse from a lower estimate at one place -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PlaceEstimates

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_bound {W R C M Q U η x e : PTm n}
    (w : Γ ⊢[PRAAx] le one W) (r : Γ ⊢[PRAAx] le one R)
    (small : Γ ⊢[PRAAx] le (two * η * M) (W * R))
    (budget : Γ ⊢[PRAAx] le (two * two * Q * U * e) (W * R * C))
    (eq : Γ ⊢[PRAAx] le (W * R * x) (two * Q * U * e + η * M * x)) :
    Γ ⊢[PRAAx] le x C := by
  apply Common.mul_cancel_le (Common.one_le_mul W R w r)
  ipra_le sl budget + 𝔞 x * sl small + 2 * sl eq

#print axioms inverse_bound

end LeanProofs.IPRA.Analysis.PlaceEstimates
