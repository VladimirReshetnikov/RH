import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateChainBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateBudget

/-! Cancel the rank-weighted part of the short covolume against the
main debit of the long volume, keeping the full unit column. The rank
of the short family may be strictly below the target dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeCancellation

open_ipra
open TerminalCompletionNormHeight (completionHeightDifference)
open TerminalLocalHeight (Budget)
open TerminalLongFormBudget (completionCost)
open TerminalRateBudget (padded)

variable {Γ : List (Fm PTm 1)}

/-- S is the far factorial, F the log denominator, E the level power.
The short price counts all k weight jets J and the c excess jets H.
The volume includes the global and finite corrections. -/
def tests (b : Budget) (u r v N base ℓ loss idx D E F S m a k c H J P Δ : PTm 1) :=
  zle (ZT.ofNat (E*F)*b.covolume)
    (ZT.ofNat (D*r)*(ZT.ofNat (m*(c*H+k*J))-ZT.ofNat (E*a*c*P))+
      ZT.ofNat (E*F*(two*(r*ℓ)))) ⋏
  zle (ZT.ofNat (S*E*F)*b.volume+ZT.ofNat (D*v*m*k*Δ))
    (ZT.ofNat (S*E*F*v*(ℓ+loss))) ⋏
  zle b.index (ZT.ofNat idx) ⋏
  zle (ZT.ofNat u*(b.short+b.gamma)) (ZT.ofNat (completionCost N base ℓ r v))

def comparison (cost t : ZT 1) (r K D E F S m a k c H P U : PTm 1) :=
  zle (ZT.ofNat (S*E*F)*(cost+ZT.ofNat (num 3)-t)+ZT.ofNat (S*E*F*(r*K)))
    (ZT.ofNat (D*r)*(ZT.ofNat (S*(m*c*H)+E*m*k*U)-ZT.ofNat (S*E*a*c*P))+
      ZT.ofNat (S*E*F*num 4))

private theorem halves (a b : PTm 1) :
    ZT.toZ Γ ⟨a,b⟩ = Groth.ι (Q.mk Γ a) - Groth.ι (Q.mk Γ b) := rfl

theorem cancel (b : Budget) (u r v N base ℓ loss idx D E F S m a k c H J P Δ U C K : PTm 1)
    (rank : Γ ⊢[PRAAx] le r v)
    (gap : Γ ⊢[PRAAx] E*U+Δ ≐ S*J)
    (bounds : Γ ⊢[PRAAx] tests b u r v N base ℓ loss idx D E F S m a k c H J P Δ) :
    let t := completionHeightDifference N base ℓ r v zero loss
      (two*(r*ℓ)+r*C*K) zero zero zero idx
    Γ ⊢[PRAAx] comparison ((padded b).total u) t r (C*K) D E F S m a k c H P U := by
  intro t
  unfold tests at bounds
  ipra_rcases bounds as ⟨short,long,index,aux⟩
  unfold comparison
  ipra_zle [t,completionHeightDifference,halves,padded,Budget.total]
    𝔞 S*zsl short + zsl long + 𝔞 (S*E*F*two)*zsl index + 𝔞 (S*E*F)*zsl aux +
      𝔞 (D*m*k*Δ)*sl rank with 𝔞 (D*r*m*k)*natEq gap

#print axioms cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeCancellation
