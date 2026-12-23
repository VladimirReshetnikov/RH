import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectorDivisor

/-! # One norm power for the projection and unit denominators

The auxiliary rank and the far cutoff do not depend on the mesh.
Set the outer power to the product of the rank and the factorial
of the cutoff, before choosing either weighted comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open Products (fact)
open TerminalRateHeckeBudget (cofinal_rank_bounds)

variable {Γ : List (Fm PTm 1)} (q : Request) (r v e g y : PTm 1)

def clearingPair : NormPair :=
  let z := principalData q q.tailOrder one
  ⟨r,v,e,pred (z.rank*fact z.far),g,y⟩

theorem clearing_pair_scales (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let F := (clearingPair q r v e g y).factors
    let z := principalData q q.tailOrder (F.precision q)
    let c := (F.scale q).c
    Γ ⊢[PRAAx] c ≐ F.degree*fact z.far*z.rank ⋏ c ≐ F.degree*z.rank*fact z.far := by
  intro F z c
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have hk : Γ ⊢[PRAAx] le one z.rank :=
    (cofinal_rank_bounds s cutoffCoordinate t one (fieldPrime s t) src.andE₁ src.andE₂ high
      (le_refl _)).andE₁
  have eq : Γ ⊢[PRAAx] F.power ≐ z.rank*fact z.far :=
    (Common.pos_of_one_le (Common.one_le_mul _ _ hk (factorial_positive z.far))).eqSymm
  have clear : Γ ⊢[PRAAx] c ≐ F.degree*(z.rank*fact z.far) := congrMul (.eqRefl _) eq
  exact .andI (clear.eqTrans (by ipra_ring)) (clear.eqTrans (mul_assoc _ _ _).eqSymm)

#print axioms clearing_pair_scales

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
