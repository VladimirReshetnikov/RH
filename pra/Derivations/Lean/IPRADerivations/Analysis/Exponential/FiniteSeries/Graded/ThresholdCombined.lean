import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ThresholdStack

/-! # A single signed charge for the threshold stack

Use the sum of the actual index, auxiliary and metric charges.
The individual charges may already contain rounded terms. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.Foundations.SignedNetBudget (stackFee)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L H F G Y h r X M W : PTm n} {k e t g C : ZT n}

theorem stack_fee_of_combined
    (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le one H) (hF : Γ ⊢[PRAAx] le one F)
    (lower : Γ ⊢[PRAAx] zle (ZT.ofNat L*halfThreshold L H F G Y) k)
    (gain : Γ ⊢[PRAAx] le (X+M*W) G)
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat two*(e+t) - g) C) :
    Γ ⊢[PRAAx] zle (stackFee H F h r L X Y k e t g)
      (ZT.ofNat (H*F)*C - ZT.ofNat (h*H*r*L*M*W)) := by
  apply stack_fee_of_threshold hL hH hF lower gain
  ipra_zle 𝔞 (two*H*F)*zsl paid + 𝔞 (h*r*Y)

/-- When the two positive rows vanish, retain the whole loss Y. -/
theorem stack_fee_of_zero_rows (hx : Γ ⊢[PRAAx] X ≐ zero) (hw : Γ ⊢[PRAAx] W ≐ zero)
    (paid : Γ ⊢[PRAAx] zle (-(ZT.ofNat (H*F)*g)) (ZT.ofNat (H*F)*C + ZT.ofNat (h*r*Y))) :
    Γ ⊢[PRAAx] zle (stackFee H F h r L X Y (ZT.ofNat zero) (ZT.ofNat zero) (ZT.ofNat zero) g)
      (ZT.ofNat (H*F)*C - ZT.ofNat (h*H*r*L*M*W)) := by
  ipra_zle [stackFee] zsl paid with -𝔞 (h*r*L*H)*natEq hx - 𝔞 (h*H*r*L*M)*natEq hw

#print axioms stack_fee_of_combined
#print axioms stack_fee_of_zero_rows

end LeanProofs.IPRA.Analysis.GradedExponential
