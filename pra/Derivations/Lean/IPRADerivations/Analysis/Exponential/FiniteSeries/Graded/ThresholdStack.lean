import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.NetThreshold
import IPRADerivations.Foundations.SignedStackCredit

/-! # From a common selector threshold to the determinant stack

The threshold is rounded upwards once per factor. Its lower bound
survives multiplication by the factor count even when it is negative. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zceil_bounds)
open LeanProofs.IPRA.Foundations.SignedNetBudget
  (stackFee stack_fee_residual stack_fee_unit_credit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L H F G Y : PTm n} {k : ZT n}
  (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le one H) (hF : Γ ⊢[PRAAx] le one F)
  (lower : Γ ⊢[PRAAx] zle (ZT.ofNat L*halfThreshold L H F G Y) k)
include hL hH hF lower

/-- The L factors together use at most half the loss Y. -/
theorem half_threshold_stack :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*H)*(ZT.ofNat (L*G) - ZT.ofNat (two*F)*k))
      (ZT.ofNat Y) := by
  have pos := Common.one_le_mul _ _ (Common.one_le_two_mul L hL) hH
  have ceil := (zceil_bounds (ZT.ofNat (two*L*H*G) - ZT.ofNat Y) _
    (Common.one_le_mul _ _ pos (Common.one_le_two_mul F hF))).andE₁
  ipra_zle [halfThreshold] zsl ceil + 𝔞 (two*H*(two*F))*zsl lower

variable {h r X M W : PTm n} {e t g : ZT n} (gain : Γ ⊢[PRAAx] le (X+M*W) G)
include gain

theorem stack_fee_of_threshold {R : ZT n}
    (room : Γ ⊢[PRAAx] zle (ZT.ofNat (two*H*F)*(ZT.ofNat two*(e+t) - g))
      (ZT.ofNat (h*r*Y) + ZT.ofNat two*R)) :
    Γ ⊢[PRAAx] zle (stackFee H F h r L X Y k e t g)
      (R - ZT.ofNat (h*H*r*L*M*W)) :=
  stack_fee_residual gain (half_threshold_stack hL hH hF lower) room

theorem stack_credit_of_threshold
    (room : Γ ⊢[PRAAx] zle (ZT.ofNat (two*H*F)*(ZT.ofNat two*(e+t) - g))
      (ZT.ofNat (h*r*Y))) :
    Γ ⊢[PRAAx] zle (stackFee H F h r L X Y k e t g)
      (-ZT.ofNat (h*H*r*L*M*W)) :=
  stack_fee_unit_credit gain (half_threshold_stack hL hH hF lower) room

#print axioms half_threshold_stack
#print axioms stack_fee_of_threshold
#print axioms stack_credit_of_threshold

end LeanProofs.IPRA.Analysis.GradedExponential
