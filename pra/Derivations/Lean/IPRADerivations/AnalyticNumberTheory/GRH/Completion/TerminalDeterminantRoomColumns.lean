import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomParts

/-! Count the short columns and the finite index on their actual dimensions.
Allow the common jet amount to be placed on either side of the covolume
and volume bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLongFormBudget (rankFactor)
open TerminalJoinNearBound (base farCutoff charge loss translateCount rankFraction)
open TerminalAmountReserve (level)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {Γ : List (Fm PTm 1)}

theorem of_columns (s : Inputs) (n t B r v τ d E F D m c H a p P : PTm 1)
    (arch W C V X index short gamma fee volumeFee : ZT 1)
    (rv : Γ ⊢[PRAAx] le r v)
    (fit : Γ ⊢[PRAAx] rankFraction s n t r v)
    (count : Γ ⊢[PRAAx] translateCount s n t B τ d v)
    (archSplit : Γ ⊢[PRAAx] zle arch (C+ZT.ofNat (monus v r)*(short+gamma)+V))
    (finiteSplit : Γ ⊢[PRAAx] zle W (ZT.ofNat two*index+ZT.ofNat (monus v r)*fee+volumeFee))
    (idx : Γ ⊢[PRAAx] zle (ZT.ofNat D*index) (ZT.ofNat (P*F*charge s n t B τ d))) :
    let ℓ := level s n t B
    let U := loss s n t B
    let K := rankFactor (farCutoff s n t) (base s n t)
    (Γ ⊢[PRAAx] zle (short+gamma) (ZT.ofNat (K*ℓ))) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat D*fee) (ZT.ofNat (P*F*ℓ))) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*C)
      (ZT.ofNat (D*r)*(ZT.ofNat (m*c*H)-ZT.ofNat (E*a*c*p))+
        ZT.ofNat (E*F*(two*(r*ℓ)))+X)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat E*(ZT.ofNat (P*F)*V+ZT.ofNat D*volumeFee)+ZT.ofNat P*X)
      (ZT.ofNat (E*P*F*v*(ℓ+U)))) →
    (Γ ⊢[PRAAx] originalNet E F D m c H a p P r v ℓ U arch W) := by
  intro ℓ U K norm price cov vol
  have aux := completion_cost (farCutoff s n t) (base s n t) r v ℓ P F D short gamma fee
    rv fit norm price
  refine original_of_parts E F D m c H a p P r v ℓ U arch W C V (ZT.ofNat P*X)
    index (short+gamma) fee volumeFee ?_ ?_ vol (index_cost s n t B τ d v P F D index count idx) aux
  · ipra_zle 𝔞 (P*F)*zsl archSplit + 𝔞 D*zsl finiteSplit
  · ipra_zle 𝔞 P*zsl cov

#print axioms of_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
