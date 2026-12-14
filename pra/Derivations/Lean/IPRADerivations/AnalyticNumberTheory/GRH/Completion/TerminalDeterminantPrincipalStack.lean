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

/-- Exact signed cost of a lower bound b on the valuation, at clearing hH. -/
def valuationFee (H S h r m X L : PTm n) (b : ZT n) :=
  ZT.ofNat (h*r)*(ZT.ofNat (m*X*H)-ZT.ofNat L) - ZT.ofNat (H*S)*b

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

/-- k is the gain, e the carry cost, t the cost of the chosen rows
including auxiliaries, and g the metric contribution. All are signed. -/
def stackFee (H S h r m X L : PTm n) (k e t g : ZT n) :=
  ZT.ofNat (h*r)*(ZT.ofNat (m*X*H)-ZT.ofNat L-ZT.ofNat (two*S*H)*k) +
  ZT.ofNat (H*S)*(ZT.ofNat two*(e+t)-g)

theorem valuation_fee_le_stack (H S h r m X L : PTm n) (k e t g q : ZT n)
    (hv : Γ ⊢[PRAAx] zle (g + ZT.ofNat two*(ZT.ofNat (h*r)*k-e-t)) q) :
    Γ ⊢[PRAAx] zle (valuationFee H S h r m X L q) (stackFee H S h r m X L k e t g) := by
  unfold valuationFee stackFee
  ipra_zle 𝔞 (H*S) * zsl hv

theorem principal_of_stack (H S h r m X L : PTm n) (k e t g q : ZT n)
    (hv : Γ ⊢[PRAAx] zle (g + ZT.ofNat two*(ZT.ofNat (h*r)*k-e-t)) q) :
    Γ ⊢[PRAAx] principalBound (h*H) r m X H L S h q (stackFee H S h r m X L k e t g) :=
  principal_of_fee _ _ _ _ _ _ _ _ _ (valuation_fee_le_stack _ _ _ _ _ _ _ _ _ _ _ _ hv)

/-- Split the exact net at the given price into an archimedean estimate,
a weighted signed sum, a joint budget and a lower bound for the period. -/
theorem net_of_split {Γ : List (Fm PTm 1)} (E F D m c H a p P r v ℓ U : PTm 1)
    (arch W A B G : ZT 1)
    (ha : Γ ⊢[PRAAx] zle arch A)
    (hw : Γ ⊢[PRAAx] zle (ZT.ofNat D*W) (ZT.ofNat (P*F)*B))
    (budget : Γ ⊢[PRAAx] zle (ZT.ofNat E*(A+B-ZT.ofNat (perCopy r v ℓ U))) G)
    (period : Γ ⊢[PRAAx] zle (ZT.ofNat F*G)
      (ZT.ofNat (D*r)*(ZT.ofNat (m*c*H)-ZT.ofNat (E*a*c*p)))) :
    Γ ⊢[PRAAx] originalNet E F D m c H a p P r v ℓ U arch W := by
  unfold originalNet
  ipra_zle 𝔞 (E*P*F)*zsl ha + 𝔞 E*zsl hw + 𝔞 (P*F)*zsl budget + 𝔞 P*zsl period

#print axioms principal_of_fee
#print axioms fee_of_principal
#print axioms valuation_fee_le_stack
#print axioms principal_of_stack
#print axioms net_of_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
