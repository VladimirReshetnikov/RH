import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionSupplyGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionIntegerEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMeshBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMovingTail

/-! The two scalar bounds may be proved under the full prime-supply
guard. The path starts late enough to pay this guard before the
real and complex observation schedules are fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RHContourTailGrid (x)
open RHEndpointUnit (cutoff unitContext)
open ScalarElevenCofinal (scalarAtCutoff11)

namespace OrdinaryInvolutionQueryRule.Request

theorem supply_sources (r : Request) (t : PTm 1) :
    [r.supplyGuard t] ⊢[PRAAx] source r.movingInputs.leftModulus r.movingInputs.twist ⋏
      source r.movingInputs.rightModulus r.movingInputs.twist :=
  (Prf.impI (r.cofinal_source t)).wk.impE Prf.hyp0.andE₁

theorem supply_large (r : Request) (t : PTm 1) :
    [r.supplyGuard t] ⊢[PRAAx] le (cutoffWithPlaces r.movingInputs (movingOrder t)) cutoffCoordinate :=
  Prf.hyp0.andE₁.andE₂

end OrdinaryInvolutionQueryRule.Request

namespace OrdinaryInvolutionBounded

theorem Parameters.integers_of_supply {Γ : List (Fm PTm 1)} (s : Parameters) (N y M : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let r := s.actual N y
    ([r.supplyGuard r.tailOrder] ⊢[PRAAx] le one M ⋏
      scalarAtCutoff11 r.movingInputs (movingOrder r.tailOrder) M) →
    (Γ ⊢[PRAAx] s.integers N y (Path.supplyIndex N y)) := by
  intro r h
  let L := r.initialLength s.W s.D s.c (s.level N y)
  let g := r.observation L
  let j := Path.supplyIndex N y
  let t := r.tailOrder
  obtain ⟨hd,hq,hJ,ht⟩ := r.moving_fields L
  ipra_rcases s.supply_floor (Γ := Γ) N y as ⟨floor,power⟩
  have mesh := (s.fixed_budget (Γ := Γ) N y).andE₂.andE₂
  have guards := r.supply_interval t j L hN floor
  have scalar := NearRowsMeshTransfer.from_guard _ _ j L x guards h.andE₂
  exact NearRowsMeshTransfer.of_scalar g r.movingInputs (movingOrder t) (RHContourQuery.lift r.w.J)
    M (r.supplyGuard t) hd hq hJ ht (r.supply_sources t) (r.supply_large t) h.andE₁
    x (s.stage N y) (s.precision N y) r.κ j L (s.center_data N y hN) mesh power guards scalar

def supplied (y : PTm 1) := Path.chosen cutoff y (Path.supplyIndex cutoff y)

def suppliedEstimate (y M : PTm 1) : Prop :=
  let r := (supplied y).actual cutoff y
  [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one M ⋏
    scalarAtCutoff11 r.movingInputs (movingOrder r.tailOrder) M

theorem rh_of_supplied (M P : PTm 1)
    (first : suppliedEstimate cutoff M) (second : suppliedEstimate (two*cutoff) P) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_integer_ranges (Path.supplyIndex cutoff cutoff) (Path.supplyIndex cutoff (two*cutoff))
    ((supplied cutoff).integers_of_supply cutoff cutoff M (le_add_left _ _) first)
    ((supplied (two*cutoff)).integers_of_supply cutoff (two*cutoff) P (le_add_left _ _) second)

#print axioms Parameters.integers_of_supply
#print axioms rh_of_supplied

end OrdinaryInvolutionBounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
