import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomPower

/-! Combine the original signed prices before any rounding. Allow a
lower-order expense on every column in addition to the short and finite
charges on missing columns. Both the archimedean and finite comparisons
can transfer signed amounts to the volume. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalAmountReserve (level)
open TerminalRateAccount (units)
open TerminalLongFormBudget (rankFactor)
open TerminalJoinNearBound (rankFraction loss)

variable {Γ : List (Fm PTm 1)}

def jointRoom (r v K w ℓ U : PTm 1) :=
  two*(r*ℓ)+num 6*v*U+v*(ℓ+U)+monus v r*(K*w+ℓ)+v*(num 500000*w)

def joint (E F D m c H a p P r v K w ℓ U : PTm 1) (arch W : ZT 1) :=
  zle (ZT.ofNat E*(ZT.ofNat (P*F)*arch+ZT.ofNat D*W))
    (ZT.ofNat (D*P*r)*(ZT.ofNat (m*c*H)-ZT.ofNat (E*a*c*p))+
      ZT.ofNat (E*P*F*jointRoom r v K w ℓ U))

theorem joint_of_parts (E F D m c H a p P r v K w ℓ U : PTm 1)
    (arch W C V X Y : ZT 1)
    (archSplit : Γ ⊢[PRAAx] zle arch
      (C+V+ZT.ofNat (monus v r*(K*w)+v*(num 500000*w))))
    (finiteSplit : Γ ⊢[PRAAx] zle (ZT.ofNat D*W)
      (ZT.ofNat (P*F*(num 6*v*U+monus v r*ℓ+v*ℓ))+Y))
    (cov : Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*C)
      (ZT.ofNat (D*r)*(ZT.ofNat (m*c*H)-ZT.ofNat (E*a*c*p))+
        ZT.ofNat (E*F*(two*(r*ℓ)))+X))
    (vol : Γ ⊢[PRAAx] zle (ZT.ofNat E*(ZT.ofNat (P*F)*V+Y)+ZT.ofNat P*X)
      (ZT.ofNat (E*P*F*v*U))) :
    Γ ⊢[PRAAx] joint E F D m c H a p P r v K w ℓ U arch W := by
  unfold joint jointRoom
  ipra_zle 𝔞 (E*P*F)*zsl archSplit + 𝔞 E*zsl finiteSplit + 𝔞 P*zsl cov + zsl vol

theorem original_of_joint (s : Inputs) (x t B prime r v E F m c H a p P : PTm 1)
    (arch W : ZT 1) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (rv : Γ ⊢[PRAAx] le r v) (fit : Γ ⊢[PRAAx] rankFraction s x t r v) :
    let z := data s x t B prime
    let K := rankFactor z.far z.base
    let D := denominator s x t B
    let w := D*units z
    let ℓ := level s x t B
    let U := loss s x t B
    (Γ ⊢[PRAAx] joint E F D m c H a p P r v K w ℓ U arch W) →
    (Γ ⊢[PRAAx] originalNet E F D m c H a p P r v ℓ U arch W) := by
  intro z K D w ℓ U price
  have low : Γ ⊢[PRAAx] le (monus v r*(K*w+ℓ)+v*(num 500000*w)) (v*ℓ) :=
    lower_terms s x t B prime r v right srcF srcG large hB rv fit
  unfold joint jointRoom at price
  unfold originalNet perCopy
  ipra_zle zsl price + 𝔞 (E*P*F)*sl low

#print axioms joint_of_parts
#print axioms original_of_joint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
