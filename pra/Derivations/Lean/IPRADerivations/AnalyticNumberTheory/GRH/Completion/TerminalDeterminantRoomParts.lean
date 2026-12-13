import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomPower

/-! Pay individual contributions at the original dimensions, before the
degree and replication factors enter. A signed transfer from the covolume
to the volume cancels exactly. The completion cost is paid only on the
missing columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLongFormBudget (rankFactor completionCost completion_budget)
open EffectiveIndexPayment (indexCharge index_charge_pay)
open TerminalJoinNearBound (charge loss translateCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {Γ : List (Fm PTm 1)}

theorem index_cost (s : Inputs) (n t B τ d v P F D : PTm 1) (index : ZT 1)
    (count : Γ ⊢[PRAAx] translateCount s n t B τ d v)
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat D*index) (ZT.ofNat (P*F*charge s n t B τ d))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D*index) (ZT.ofNat (P*F*(num 3*v*loss s n t B))) := by
  have idx : Γ ⊢[PRAAx] le (charge s n t B τ d) (num 3*v*loss s n t B) :=
    index_charge_pay τ d v _ _ _ _ count
  ipra_zle zsl paid + 𝔞 (P*F)*sl idx

theorem completion_cost (N b r v ℓ P F D : PTm 1) (short gamma fee : ZT 1)
    (rv : Γ ⊢[PRAAx] le r v)
    (fit : Γ ⊢[PRAAx] le (rankFactor N b*v) ((rankFactor N b+one)*r))
    (norm : Γ ⊢[PRAAx] zle (short+gamma) (ZT.ofNat (rankFactor N b*ℓ)))
    (price : Γ ⊢[PRAAx] zle (ZT.ofNat D*fee) (ZT.ofNat (P*F*ℓ))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (monus v r)*(ZT.ofNat (P*F)*(short+gamma)+ZT.ofNat D*fee))
      (ZT.ofNat (P*F*v*ℓ)) := by
  have paid := completion_budget N b ℓ r v rv fit
  unfold completionCost at paid
  ipra_zle 𝔞 (monus v r*P*F)*zsl norm + 𝔞 (monus v r)*zsl price + 𝔞 (P*F)*sl paid

theorem original_of_parts (E F D m c H a p P r v ℓ U : PTm 1)
    (arch W C V X index aux fee volumeFee : ZT 1)
    (split : Γ ⊢[PRAAx] zle (ZT.ofNat (P*F)*arch+ZT.ofNat D*W)
      (ZT.ofNat (P*F)*(C+ZT.ofNat (monus v r)*aux+V)+
        ZT.ofNat D*(ZT.ofNat two*index+ZT.ofNat (monus v r)*fee+volumeFee)))
    (cov : Γ ⊢[PRAAx] zle (ZT.ofNat (E*P*F)*C)
      (ZT.ofNat (D*P*r)*(ZT.ofNat (m*c*H)-ZT.ofNat (E*a*c*p))+
        ZT.ofNat (E*P*F*(two*(r*ℓ)))+X))
    (vol : Γ ⊢[PRAAx] zle (ZT.ofNat E*(ZT.ofNat (P*F)*V+ZT.ofNat D*volumeFee)+X)
      (ZT.ofNat (E*P*F*v*(ℓ+U))))
    (idx : Γ ⊢[PRAAx] zle (ZT.ofNat D*index) (ZT.ofNat (P*F*(num 3*v*U))))
    (completion : Γ ⊢[PRAAx] zle (ZT.ofNat (monus v r)*(ZT.ofNat (P*F)*aux+ZT.ofNat D*fee))
      (ZT.ofNat (P*F*v*ℓ))) :
    Γ ⊢[PRAAx] originalNet E F D m c H a p P r v ℓ U arch W := by
  unfold originalNet perCopy
  ipra_zle 𝔞 E*zsl split + zsl cov + zsl vol + 𝔞 (E*two)*zsl idx + 𝔞 E*zsl completion

#print axioms index_cost
#print axioms completion_cost
#print axioms original_of_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
