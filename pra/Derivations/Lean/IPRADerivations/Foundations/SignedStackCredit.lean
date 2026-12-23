import IPRADerivations.Foundations.SignedNetBudget

/-! # Signed credit in the determinant stack fee

The principal gain X omits M copies of W. A lower bound for the
full gain can therefore pay the exact missing unit contribution.
The remaining half of Y is available for the change of basis and
the metric, with an optional signed residual R. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Foundations.SignedNetBudget

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H F L X M W G Y : PTm n} {k : ZT n}
  (gain : Γ ⊢[PRAAx] le (X+M*W) G)
  (chain : Γ ⊢[PRAAx] zle
    (ZT.ofNat (two*H)*(ZT.ofNat (L*G) - ZT.ofNat (two*F)*k)) (ZT.ofNat Y))
include gain chain

/-- Keep the second half of the loss until the auxiliary terms are known. -/
theorem stack_fee_half_loss (h r : PTm n) (e t g : ZT n) :
    Γ ⊢[PRAAx] zle (ZT.ofNat two*stackFee H F h r L X Y k e t g)
      (ZT.ofNat (two*H*F)*(ZT.ofNat two*(e+t) - g) -
        ZT.ofNat (h*r*Y) - ZT.ofNat (two*h*H*r*L*M*W)) := by
  ipra_zle [stackFee] 𝔞 (h*r)*zsl chain + 𝔞 (two*h*r*H*L)*sl gain

variable {h r : PTm n} {e t g : ZT n}

theorem stack_fee_residual {R : ZT n}
    (room : Γ ⊢[PRAAx] zle (ZT.ofNat (two*H*F)*(ZT.ofNat two*(e+t) - g))
      (ZT.ofNat (h*r*Y) + ZT.ofNat two*R)) :
    Γ ⊢[PRAAx] zle (stackFee H F h r L X Y k e t g)
      (R - ZT.ofNat (h*H*r*L*M*W)) := by
  apply IntOrder.zle_scale_cancel Common.one_le_two
  ipra_zle zsl (stack_fee_half_loss gain chain h r e t g) + zsl room

/-- With no residual the full unit contribution appears with negative sign. -/
theorem stack_fee_unit_credit
    (room : Γ ⊢[PRAAx] zle (ZT.ofNat (two*H*F)*(ZT.ofNat two*(e+t) - g))
      (ZT.ofNat (h*r*Y))) :
    Γ ⊢[PRAAx] zle (stackFee H F h r L X Y k e t g)
      (-ZT.ofNat (h*H*r*L*M*W)) := by
  apply IntOrder.zle_scale_cancel Common.one_le_two
  ipra_zle zsl (stack_fee_half_loss gain chain h r e t g) + zsl room

#print axioms stack_fee_half_loss
#print axioms stack_fee_residual
#print axioms stack_fee_unit_credit

end LeanProofs.IPRA.Foundations.SignedNetBudget
