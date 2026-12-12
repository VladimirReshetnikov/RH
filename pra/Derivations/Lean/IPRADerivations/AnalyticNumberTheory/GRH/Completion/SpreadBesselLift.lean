import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkMass
import IPRADerivations.Core.SelectedProductMargin

/-! The cumulative error in the m lifted weights costs a single
factor two when 2m times the maximum shift fits in the base weight.
This bound uses only integer products. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselLift

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step (w d m : PTm n)
    (ih : Γ ⊢[PRAAx] le ((w+d)*pw (w+d) m) ((w+d)*pw w m + m*d*pw (w+d) m)) :
    Γ ⊢[PRAAx] le ((w+d)*pw (w+d) (succ m))
      ((w+d)*pw w (succ m)+succ m*d*pw (w+d) (succ m)) := by
  ipra_rw* [pw_succ]
  ipra_le 𝔞 w*sl ih + 𝔞 m*𝔞 d*𝔞 d*𝔞 (pw (w+d) m)

theorem boundary (w d m : PTm n) :
    Γ ⊢[PRAAx] le ((w+d)*pw (w+d) m) ((w+d)*pw w m + m*d*pw (w+d) m) := by
  ipra_induct m
  · ipra_rw* [pw_zero]
    ipra_le!
  · ipra_step [ih]
    exact step _ _ _ ih

theorem lifted (w d m : PTm n) (hw : Γ ⊢[PRAAx] le one w)
    (small : Γ ⊢[PRAAx] le (two*m*d) w) :
    Γ ⊢[PRAAx] le (pw (w+d) m) (pw w m*two) := by
  have pos : Γ ⊢[PRAAx] le one (w+d) := by ipra_le! with [hw]
  apply Common.mul_cancel_le pos
  ipra_le 2*sl (boundary w d m) + (sl small+𝔞 d)*𝔞 (pw (w+d) m)

theorem degree (w d k m : PTm n) (hw : Γ ⊢[PRAAx] le one w)
    (small : Γ ⊢[PRAAx] le (two*m*d) w) :
    Γ ⊢[PRAAx] le (pw (pw (w+d) (k+m)) m)
      (pw w (m*(k+m))*pw two (k+m)) :=
  le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (k+m) (lifted w d m hw small))

#print axioms degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselLift
