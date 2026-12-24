import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates

/-! # A lower bound for a peak from the full product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PlacePeakLower

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {X r G M Q W E : PTm n}

theorem high (hx : Γ ⊢[PRAAx] le one X) (hr : Γ ⊢[PRAAx] le one r)
    (room : Γ ⊢[PRAAx] le (two * G * M) X)
    (low : Γ ⊢[PRAAx] le Q (G * W))
    (cap : Γ ⊢[PRAAx] le (pw X r * W) (M * (Q + r * X * E))) :
    Γ ⊢[PRAAx] le (Q * pw X (pred r)) (two * G * M * r * E) := by
  have fit := le_trans room (le_congr (pw_one X) (.eqRefl _) (pw_le_pw_exp hx hr))
  have h : Γ ⊢[PRAAx] le (pw X r * Q) (two * G * M * r * X * E) := by
    ipra_le 𝔞 Q * sl fit + 𝔞 (two * pw X r) * sl low + 𝔞 (two * G) * sl cap
  have e := (congrAp2 powF (Common.pos_of_one_le hr) (.eqRefl X)).eqTrans (pw_succ X (pred r))
  apply Common.mul_cancel_le hx
  exact le_congr ((congrMul e (.eqRefl Q)).eqTrans (by ipra_ring)) (by ipra_ring) h

#print axioms high

end LeanProofs.IPRA.Analysis.PlacePeakLower
