import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantDimensions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCancellation

/-! Evaluate the three dimension-dependent allowances at the saturated
rank and translate count. Neither the logarithm nor the rank need be
positive for these identities. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalJoinNearBound (base farCutoff baseLogNum baseLogDen charge loss)
open TerminalAmountReserve (level)
open TerminalLongFormBudget (rankFactor completionCost)
open EffectiveIndexPayment (indexCharge errorUnit)

variable {Γ : List (Fm PTm 1)}

theorem index_saturated (K L Z k A C : PTm 1) :
    Γ ⊢[PRAAx] indexCharge (num 3*(K+one)*(L*k)) one A L Z C ≐
      num 3*((K+one)*(Z*k))*((A*pw L (num 4))*C) := by
  unfold indexCharge errorUnit
  have h : Γ ⊢[PRAAx] pw L (num 4) ≐ pw L (num 3)*L := pw_succ L (num 3)
  ipra_rw [h]
  ipra_ring

theorem completion_saturated (N b ℓ x : PTm 1) :
    let K := rankFactor N b
    Γ ⊢[PRAAx] completionCost N b ℓ (K*x) ((K+one)*x) ≐ ((K+one)*x)*ℓ := by
  intro K
  have gap : Γ ⊢[PRAAx] monus ((K+one)*x) (K*x) ≐ x := by
    have v : Γ ⊢[PRAAx] (K+one)*x ≐ x+K*x := by ipra_ring
    have r : Γ ⊢[PRAAx] K*x ≐ zero+K*x := (zero_add _).eqSymm
    exact (congrMonus v r).eqTrans ((monus_add_add x zero (K*x)).eqTrans (monus_zero x))
  exact congrMul (congrMul (.eqRefl _) gap) (.eqRefl _)

variable (s : Inputs) (t B k : PTm 1)

theorem index_exact :
    let n := cutoffCoordinate
    Γ ⊢[PRAAx] charge s n t B (steps s t B k) one ≐ num 3*width s t B k*loss s n t B := by
  intro n
  exact index_saturated (factor s t) (baseLogNum s n t B) (baseLogDen s n t B) k _ _

theorem room_exact :
    let n := cutoffCoordinate
    let ℓ := level s n t B
    let U := loss s n t B
    let r := rank s t B k
    let v := width s t B k
    let idx := charge s n t B (steps s t B k) one
    Γ ⊢[PRAAx] room (farCutoff s n t) (base s n t) ℓ U idx v r ≐
      two*(r*ℓ)+v*(two*ℓ+num 7*U) := by
  intro n ℓ U r v idx
  have i : Γ ⊢[PRAAx] idx ≐ num 3*v*U := index_exact s t B k
  have c : Γ ⊢[PRAAx] completionCost (farCutoff s n t) (base s n t) ℓ r v ≐ v*ℓ :=
    completion_saturated _ _ _ (baseLogDen s n t B*k)
  unfold room
  ipra_rw [i,c]
  ipra_ring

#print axioms index_saturated
#print axioms completion_saturated
#print axioms index_exact
#print axioms room_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
