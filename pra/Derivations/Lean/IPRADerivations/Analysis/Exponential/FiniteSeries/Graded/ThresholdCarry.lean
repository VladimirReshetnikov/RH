import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ThresholdStack

/-! # A dimension bound for the carry in a determinant stack

The carry can use half the loss on d columns. Only h*r columns earn
the threshold, so the difference of the two loss allowances remains
in the signed budget for the rows and the metric. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.Foundations.SignedNetBudget (stackFee)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Keep d independent of h*r, including when the carry covers auxiliary columns. -/
theorem stack_fee_of_carry {L H F G Y h r X M W d e : PTm n} {k t g U : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le one H) (hF : Γ ⊢[PRAAx] le one F)
    (lower : Γ ⊢[PRAAx] zle (ZT.ofNat L*halfThreshold L H F G Y) k)
    (gain : Γ ⊢[PRAAx] le (X+M*W) G)
    (carry : Γ ⊢[PRAAx] le (two*(two*F*H)*e) (d*Y))
    (room : Γ ⊢[PRAAx] zle (ZT.ofNat (d*Y) + ZT.ofNat (two*F*H)*(ZT.ofNat two*t - g))
      (ZT.ofNat (h*r*Y) + ZT.ofNat two*(U + ZT.ofNat (h*H*r*L*M*W)))) :
    Γ ⊢[PRAAx] zle (stackFee H F h r L X Y k (ZT.ofNat e) t g) U := by
  have paid := stack_fee_of_threshold (h := h) (r := r) (e := ZT.ofNat e) (t := t) (g := g)
    (R := U + ZT.ofNat (h*H*r*L*M*W)) hL hH hF lower gain
    (by ipra_zle sl carry + zsl room)
  ipra_zle zsl paid

#print axioms stack_fee_of_carry

end LeanProofs.IPRA.Analysis.GradedExponential
