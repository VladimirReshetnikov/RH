import IPRADerivations.Foundations.SignedUnitNet

/-! Transfer a net budget across a change of both signed components. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Foundations.SignedNetBudget

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_net_cut (E F D m c J a p S H ℓ U X Y X' Y' R : PTm n)
    (cut : Γ ⊢[PRAAx] le (m*H*X+Y') (m*H*X'+Y))
    (paid : Γ ⊢[PRAAx] unitNet E F D m c J a p S H ℓ U X' (Y'+R)) :
    Γ ⊢[PRAAx] unitNet E F D m c J a p S H ℓ U X (Y+R) := by
  unfold unitNet at paid ⊢
  ipra_le sl paid + 𝔞 (E*D)*sl cut

#print axioms unit_net_cut

end LeanProofs.IPRA.Foundations.SignedNetBudget
