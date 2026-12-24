import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates

/-! # Weighted product estimates with a coordinate error -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.WeightedProductBudget

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {Q R L s d C D₀ A B H Y Z h t L₀ Δ Δ₀ : PTm n}

/-- Control the weighted output by recovering the first input from the frame. -/
theorem bound (hQ : Γ ⊢[PRAAx] le one Q) (hR : Γ ⊢[PRAAx] le one R)
    (prod : Γ ⊢[PRAAx] le (Q*Z) (two*A*B + D₀*h*Y))
    (first : Γ ⊢[PRAAx] le (t*A) (two*H)) (second : Γ ⊢[PRAAx] le B (two*L*Y))
    (small : Γ ⊢[PRAAx] le t s) (low : Γ ⊢[PRAAx] le (R*h) (two*H))
    (budget : Γ ⊢[PRAAx] le (two*two*two*L*R + two*s*D₀) (Q*R*d*C)) :
    Γ ⊢[PRAAx] le (t*Z) (d*C*H*Y) := by
  have aux : Γ ⊢[PRAAx] le (Q*(t*Z)) ((two*two*two*L*H + s*D₀*h)*Y) := by
    ipra_le 𝔞 t * sl prod + 𝔞 (two*B) * sl first +
      𝔞 (two*two*H) * sl second + 𝔞 (D₀*h*Y) * sl small
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hQ hR)
  ipra_le 𝔞 R * sl aux + 𝔞 (s*D₀*Y) * sl low + 𝔞 (H*Y) * sl budget

/-- A budget independent of the weight and the precision. -/
theorem fit (large : Γ ⊢[PRAAx] le L (L₀*Q)) (err : Γ ⊢[PRAAx] le (s*Δ) (Δ₀*Q*R))
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (two*two*two*L*R + two*s*(two*two*Δ*d))
      (Q*R*d*(two*two*two*(L₀+Δ₀))) := by
  ipra_le 𝔞 (two*two*two*R) * sl large + 𝔞 (two*two*two*d) * sl err +
    𝔞 (two*two*two*L₀*Q*R) * sl hd

#print axioms bound
#print axioms fit

end LeanProofs.IPRA.Analysis.WeightedProductBudget
