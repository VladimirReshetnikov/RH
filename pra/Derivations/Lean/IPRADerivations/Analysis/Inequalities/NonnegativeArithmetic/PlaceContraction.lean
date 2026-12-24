import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderTactics

/-! # Contraction when both estimates use the same place -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.PlaceEstimates

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Cancel the common scale after absorbing the two coefficients.
Only the second summand needs the lower bound on y. -/
private theorem absorb {P c G L J h y a t : PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (hy : Γ ⊢[PRAAx] le one y)
    (gain : Γ ⊢[PRAAx] le (c * G) P) (loss : Γ ⊢[PRAAx] le (c * L) (P * J))
    (bound : Γ ⊢[PRAAx] le (P * a * y) (G * h * y + L * t)) :
    Γ ⊢[PRAAx] le (c * a) (h + J * t) := by
  refine Common.mul_cancel_le hp (Common.mul_cancel_le hy ?_)
  ipra_le 𝔞 c * sl bound + 𝔞 (h*y) * sl gain + 𝔞 t * sl loss + 𝔞 (P*J*t) * sl hy

theorem contract_same {Q R U F C A J η s h y a t : PTm n}
    (hq : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] le one R) (hy : Γ ⊢[PRAAx] le one y)
    (gain : Γ ⊢[PRAAx] le (two * C * (two * F * η + R * η * A)) (Q * R * R))
    (loss : Γ ⊢[PRAAx] le (two * C * (two * two * F * Q * U)) (Q * R * R * J))
    (high : Γ ⊢[PRAAx] le (Q * R * a) (two * F * s + η * A * h))
    (low : Γ ⊢[PRAAx] le (R * s * y) (two * Q * U * t + η * h * y)) :
    Γ ⊢[PRAAx] le (two * C * a) (h + J * t) := by
  have hp := Common.one_le_mul _ _ (Common.one_le_mul _ _ hq hr) hr
  refine absorb hp hy gain loss ?_
  ipra_le 𝔞 (R*y) * sl high + 𝔞 (two*F) * sl low

#print axioms absorb
#print axioms contract_same

end LeanProofs.IPRA.Analysis.PlaceEstimates
