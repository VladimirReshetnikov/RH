import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomPower

/-! Local signed fees and the four separate estimates for the original determinant.
The far factorial S and the price factorial F enter at different stages. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_scale_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Foundations.SignedNetBudget
  (valuationFee stackFee valuation_fee_le_stack net_of_split)

theorem principal_of_fee (H S h r m X L : PTm n) (b R : ZT n)
    (fee : Γ ⊢[PRAAx] zle (valuationFee H S h r m X L b) R) :
    Γ ⊢[PRAAx] principalBound (h*H) r m X H L S h b R := by
  unfold principalBound
  unfold valuationFee at fee
  ipra_zle 𝔞 (h*H) * zsl fee

theorem fee_of_principal (H S h r m X L : PTm n) (b R : ZT n)
    (hh : Γ ⊢[PRAAx] le one h) (hH : Γ ⊢[PRAAx] le one H)
    (cost : Γ ⊢[PRAAx] principalBound (h*H) r m X H L S h b R) :
    Γ ⊢[PRAAx] zle (valuationFee H S h r m X L b) R := by
  unfold principalBound at cost
  unfold valuationFee
  apply zle_scale_cancel (Common.one_le_mul h H hh hH)
  ipra_zle zsl cost

theorem principal_of_stack (H S h r m X L : PTm n) (k e t g q : ZT n)
    (hv : Γ ⊢[PRAAx] zle (g + ZT.ofNat two*(ZT.ofNat (h*r)*k-e-t)) q) :
    Γ ⊢[PRAAx] principalBound (h*H) r m X H L S h q (stackFee H S h r m X L k e t g) :=
  principal_of_fee _ _ _ _ _ _ _ _ _ (valuation_fee_le_stack _ _ _ _ _ _ _ _ _ _ _ _ hv)

#print axioms principal_of_fee
#print axioms fee_of_principal
#print axioms valuation_fee_le_stack
#print axioms principal_of_stack
#print axioms net_of_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
