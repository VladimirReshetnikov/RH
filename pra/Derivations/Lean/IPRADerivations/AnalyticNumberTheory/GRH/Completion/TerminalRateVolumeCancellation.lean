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

/-- The complete signed price before the index charge. -/
def combined (b : Budget) (u : PTm 1) :=
  b.covolume + b.volume + ZT.ofNat u * (b.short + b.gamma)

/-- Compare the combined price with the sum of the three allowances,
using S E F as a common denominator. -/
def joint (b : Budget) (u S E F : PTm 1) (cov : ZT 1) (debit volume aux : PTm 1) :=
  zle (ZT.ofNat (S*E*F) * combined b u + ZT.ofNat debit)
    (ZT.ofNat S * cov + ZT.ofNat volume + ZT.ofNat (S*E*F*aux))

theorem of_separate {b : Budget} {u S E F : PTm 1} {cov : ZT 1} {debit volume aux : PTm 1}
    (short : Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*b.covolume) cov)
    (long : Γ ⊢[PRAAx] zle (ZT.ofNat (S*E*F)*b.volume+ZT.ofNat debit) (ZT.ofNat volume))
    (tail : Γ ⊢[PRAAx] zle (ZT.ofNat u*(b.short+b.gamma)) (ZT.ofNat aux)) :
    Γ ⊢[PRAAx] joint b u S E F cov debit volume aux := by
  unfold joint combined
  ipra_zle 𝔞 S*zsl short + zsl long + 𝔞 (S*E*F)*zsl tail

/-- S is the far factorial, F the log denominator, E the level power.
The short price counts all k weight jets J and the c excess jets H.
The volume includes the global and finite corrections. -/
def tests (b : Budget) (u r v N base ℓ loss idx D E F S m a k c H J P Δ : PTm 1) :=
  joint b u S E F
    (ZT.ofNat (D*r)*(ZT.ofNat (m*(c*H+k*J))-ZT.ofNat (E*a*c*P))+
      ZT.ofNat (E*F*(two*(r*ℓ))))
    (D*v*m*k*Δ) (S*E*F*v*(ℓ+loss)) (completionCost N base ℓ r v) ⋏
  zle b.index (ZT.ofNat idx)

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
  unfold tests joint combined at bounds
  ipra_rcases bounds as ⟨price,index⟩
  unfold comparison
  ipra_zle [t,completionHeightDifference,halves,padded,Budget.total]
    zsl price + 𝔞 (S*E*F*two)*zsl index +
      𝔞 (D*m*k*Δ)*sl rank with 𝔞 (D*r*m*k)*natEq gap

#print axioms of_separate
#print axioms cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeCancellation
