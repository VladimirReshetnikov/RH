import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates

/-! # A uniform bound for the evaluation of the full product -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.PlaceProductUpper

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)} {X r M Q W E c : PTm n}

/-- The extra X at the exceptional factor completes a full power of X,
so the final bound is independent of X. -/
theorem upper (hx : Γ ⊢[PRAAx] le one X) (hr : Γ ⊢[PRAAx] le one r)
    (seed : Γ ⊢[PRAAx] le E (c * Q * pw X (pred r)))
    (cap : Γ ⊢[PRAAx] le (pw X r * W) (M * (Q + r * X * E))) :
    Γ ⊢[PRAAx] le W (M * (one + r*c) * Q) := by
  have e := (congrAp2 powF (Common.pos_of_one_le hr) (.eqRefl X)).eqTrans (pw_succ X (pred r))
  have h : Γ ⊢[PRAAx] le (X*E) (c*Q*pw X r) := by
    refine le_congr (.eqRefl _) (Prf.eqTrans ?_ (congrMul (.eqRefl _) e.eqSymm))
      (mul_le_mul_left X seed)
    ipra_ring
  have pos := pw_one_le hx r
  apply Common.mul_cancel_le pos
  ipra_le sl cap + 𝔞 (M*r) * sl h + 𝔞 (M*Q) * sl pos

#print axioms upper

end LeanProofs.IPRA.Analysis.PlaceProductUpper
