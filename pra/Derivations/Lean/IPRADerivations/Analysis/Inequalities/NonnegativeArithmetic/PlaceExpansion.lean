import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates

/-! # Absorb multiplication errors in expansion and contraction estimates -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.PlaceEstimates

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {Q R U T P A L C η a h : PTm n}

/-- A lower bound on one evaluation suffices for growth of the height. -/
theorem expand (hq : Γ ⊢[PRAAx] le one Q) (hu : Γ ⊢[PRAAx] le one U)
    (gain : Γ ⊢[PRAAx] le (two * Q * U * T + η * A) (P * R))
    (low : Γ ⊢[PRAAx] le (P * R * h) (two * Q * U * a + η * A * h)) :
    Γ ⊢[PRAAx] le (T * h) a := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_two_mul _ hq) hu)
  ipra_le 𝔞 h * sl gain + sl low

/-- A small evaluation away from the chosen cell gives contraction directly. -/
theorem contract_other (hq : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] le one R)
    (gain : Γ ⊢[PRAAx] le (two * C * (two * L * U + η * A)) (Q * R))
    (high : Γ ⊢[PRAAx] le (Q * R * a) (two * L * U * h + η * A * h)) :
    Γ ⊢[PRAAx] le (two * C * a) h := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hq hr)
  ipra_le 𝔞 h * sl gain + 𝔞 (two*C) * sl high

#print axioms expand
#print axioms contract_other

end LeanProofs.IPRA.Analysis.PlaceEstimates
