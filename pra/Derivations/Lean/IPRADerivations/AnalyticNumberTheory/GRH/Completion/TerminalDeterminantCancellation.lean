import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCorrections

/-! Cancel the full unit column against its contribution to the finite row before either rounding. The residual row can have either sign. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLongFormBudget (completionCost)
open TerminalRateExactFees (ceil)

variable {Γ : List (Fm PTm 1)}

def room (N b ℓ loss idx v r : PTm 1) :=
  two*(r*ℓ)+two*idx+completionCost N b ℓ r v+v*(ℓ+loss)

def netBound (E F D m c H a P r L : PTm 1) (arch W : ZT 1) :=
  zle (ZT.ofNat E*(ZT.ofNat F*(arch-ZT.ofNat L)+ZT.ofNat D*W))
    (ZT.ofNat (D*r)*(ZT.ofNat (m*c*H)-ZT.ofNat (E*a*c*P)))

theorem remove_units (S E F D m k c H a P U r L : PTm 1) (arch W W' : ZT 1)
    (fees : Γ ⊢[PRAAx] zle (ZT.ofNat S*W) (ZT.ofNat (r*m*k*U)+ZT.ofNat S*W'))
    (bound : Γ ⊢[PRAAx] netBound E F D m c H a P r L arch W') :
    Γ ⊢[PRAAx] zle (ZT.ofNat (S*E)*(ZT.ofNat F*(arch-ZT.ofNat L)+ZT.ofNat D*W))
      (dividend r D E S m a k c H P U) := by
  unfold netBound at bound
  unfold dividend
  ipra_zle 𝔞 S*zsl bound + 𝔞 (D*E)*zsl fees

theorem after_fees (N b ℓ loss idx v r D E F S m a k c H P U : PTm 1) (arch W W' : ZT 1)
    (hf : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one (S*E*F))
    (fees : Γ ⊢[PRAAx] zle (ZT.ofNat S*W) (ZT.ofNat (r*m*k*U)+ZT.ofNat S*W'))
    (bound : Γ ⊢[PRAAx] netBound E F D m c H a P r (room N b ℓ loss idx v r) arch W') :
    Γ ⊢[PRAAx] zle arch (exponent N b ℓ loss idx v r D E F S m a k c H P U -
      ceil (ZT.ofNat D*W) (one*F)) :=
  before_rounding S E F (room N b ℓ loss idx v r) _ _ _ hf hd
    (remove_units S E F D m k c H a P U r _ arch W W' fees bound)

#print axioms remove_units
#print axioms after_fees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
