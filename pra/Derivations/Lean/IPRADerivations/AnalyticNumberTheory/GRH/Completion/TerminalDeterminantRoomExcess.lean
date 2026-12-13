import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomSpare

/-! The difference between the original width after replication and
the saturated width pays additional errors in the powered determinant.
Its size is explicit, even when it is too small for another whole copy. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalJoinNearBound (base farCutoff baseLogDen charge loss rankFraction)
open TerminalAmountReserve (level)

variable {Γ : List (Fm PTm 1)}

def extra (K Z P h r v ℓ U : PTm 1) :=
  Z*P*h*rankRest K r v*(two*ℓ+num 7*U)

theorem exact_copy_cost (K Z P h r v ℓ U : PTm 1)
    (fit : Γ ⊢[PRAAx] le (K*v) ((K+one)*r)) :
    Γ ⊢[PRAAx] K*Z*P*h*perCopy r v ℓ U+extra K Z P h r v ℓ U ≐
      perCopy (K*(Z*(P*h*r))) ((K+one)*(Z*(P*h*r))) ℓ U := by
  unfold extra perCopy rankRest
  ipra_lc -𝔞 (Z*P*h*(two*ℓ+num 7*U))*natEq (eq_add_of_le fit)

theorem with_extra (K Z P h r v ℓ U E F D m c H a p L : PTm 1)
    (arch W arch₀ W₀ : ZT 1)
    (paid : Γ ⊢[PRAAx] K*Z*P*h*perCopy r v ℓ U+extra K Z P h r v ℓ U ≐ L)
    (row : Γ ⊢[PRAAx] zle (ZT.ofNat F*arch+ZT.ofNat D*W)
      (ZT.ofNat (K*Z*h)*(ZT.ofNat (P*F)*arch₀+ZT.ofNat D*W₀)+
        ZT.ofNat (F*extra K Z P h r v ℓ U)))
    (net : Γ ⊢[PRAAx] originalNet E F D m c H a p P r v ℓ U arch₀ W₀) :
    Γ ⊢[PRAAx] netBound E F D m c H a p (K*(Z*(P*h*r))) L arch W := by
  unfold originalNet at net
  unfold netBound
  ipra_zle 𝔞 (K*Z*h)*zsl net + 𝔞 E*zsl row with -𝔞 (E*F)*natEq paid

theorem extra_room (s : Inputs) (t B P h r v : PTm 1)
    (fit : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v) :
    let n := cutoffCoordinate
    let ℓ := level s n t B
    let U := loss s n t B
    let K := factor s t
    let Z := baseLogDen s n t B
    let k := P*h*r
    Γ ⊢[PRAAx] K*Z*P*h*perCopy r v ℓ U+extra K Z P h r v ℓ U ≐
      room (farCutoff s n t) (base s n t) ℓ U (charge s n t B (steps s t B k) one)
        (width s t B k) (rank s t B k) := by
  intro n ℓ U K Z k
  exact (exact_copy_cost K Z P h r v ℓ U fit).eqTrans (room_exact s t B k).eqSymm

#print axioms exact_copy_cost
#print axioms with_extra
#print axioms extra_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
