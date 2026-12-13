import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantReplication

/-! Transfer a signed estimate at the original dimensions to the replicated
determinant. The finite residual already incorporates P. Only the archimedean
row gets another factor P in this step. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalJoinNearBound (base farCutoff baseLogDen charge loss rankFraction)
open TerminalAmountReserve (level)

variable {Γ : List (Fm PTm 1)}

def perCopy (r v ℓ U : PTm 1) := two*(r*ℓ)+v*(two*ℓ+num 7*U)

def originalNet (E F D m c H a p P r v ℓ U : PTm 1) (arch W : ZT 1) :=
  zle (ZT.ofNat E*(ZT.ofNat (P*F)*(arch-ZT.ofNat (perCopy r v ℓ U))+ZT.ofNat D*W))
    (ZT.ofNat (D*P*r)*(ZT.ofNat (m*c*H)-ZT.ofNat (E*a*c*p)))

theorem copy_cost (K Z P h r v ℓ U : PTm 1)
    (fit : Γ ⊢[PRAAx] le (K*v) ((K+one)*r)) :
    Γ ⊢[PRAAx] le (K*Z*P*h*perCopy r v ℓ U)
      (perCopy (K*(Z*(P*h*r))) ((K+one)*(Z*(P*h*r))) ℓ U) := by
  unfold perCopy
  ipra_le 𝔞 (two*ℓ+num 7*U)*sl (width_covers K Z P h r v fit)

theorem copy_net (K Z P h r v ℓ U E F D m c H a p L : PTm 1)
    (arch W arch₀ W₀ : ZT 1)
    (paid : Γ ⊢[PRAAx] le (K*Z*P*h*perCopy r v ℓ U) L)
    (ha : Γ ⊢[PRAAx] zle arch (ZT.ofNat (K*Z*P*h)*arch₀))
    (hw : Γ ⊢[PRAAx] zle W (ZT.ofNat (K*Z*h)*W₀))
    (net : Γ ⊢[PRAAx] originalNet E F D m c H a p P r v ℓ U arch₀ W₀) :
    Γ ⊢[PRAAx] netBound E F D m c H a p (K*(Z*(P*h*r))) L arch W := by
  unfold originalNet at net
  unfold netBound
  ipra_zle 𝔞 (K*Z*h)*zsl net + 𝔞 (E*F)*zsl ha + 𝔞 (E*D)*zsl hw + 𝔞 (E*F)*sl paid

variable (s : Inputs) (t B P h r v : PTm 1)

theorem replicated_room (fit : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v) :
    let n := cutoffCoordinate
    let ℓ := level s n t B
    let U := loss s n t B
    let J := factor s t*baseLogDen s n t B
    let k := P*h*r
    Γ ⊢[PRAAx] le (J*P*h*perCopy r v ℓ U)
      (room (farCutoff s n t) (base s n t) ℓ U (charge s n t B (steps s t B k) one)
        (width s t B k) (rank s t B k)) := by
  intro n ℓ U J k
  exact le_congr (.eqRefl _) (room_exact s t B k).eqSymm
    (copy_cost (factor s t) (baseLogDen s n t B) P h r v ℓ U fit)

theorem replicated_net (E F D m c H a p : PTm 1) (arch W arch₀ W₀ : ZT 1)
    (fit : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (ha : Γ ⊢[PRAAx] zle arch (ZT.ofNat (factor s t*baseLogDen s cutoffCoordinate t B*P*h)*arch₀))
    (hw : Γ ⊢[PRAAx] zle W (ZT.ofNat (factor s t*baseLogDen s cutoffCoordinate t B*h)*W₀))
    (net : Γ ⊢[PRAAx] originalNet E F D m c H a p P r v
      (level s cutoffCoordinate t B) (loss s cutoffCoordinate t B) arch₀ W₀) :
    let n := cutoffCoordinate
    let k := P*h*r
    let A := room (farCutoff s n t) (base s n t) (level s n t B) (loss s n t B)
      (charge s n t B (steps s t B k) one) (width s t B k) (rank s t B k)
    Γ ⊢[PRAAx] netBound E F D m c H a p (rank s t B k) A arch W :=
  copy_net (factor s t) (baseLogDen s cutoffCoordinate t B) P h r v _ _
    E F D m c H a p _ arch W arch₀ W₀ (replicated_room s t B P h r v fit) ha hw net

#print axioms copy_cost
#print axioms copy_net
#print axioms replicated_room
#print axioms replicated_net

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
