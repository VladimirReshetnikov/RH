import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionScalarEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalContextInterval

/-! Ordinary RH from two local choices. Apply the moving power
bound on the fixed mesh after eliminating the multiplier inside
each maximal consistent extension of the cofinal guard. -/

set_option autoImplicit false
set_option maxHeartbeats 1440000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHContourTailGrid (x)
open RHEndpointUnit (cutoff unitContext)
open TerminalContext (localScalar of_local_scalar)

def localEstimate (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  localScalar r.movingInputs (movingOrder r.tailOrder) (r.cofinalGuard r.tailOrder)

theorem integers_of_local (y : PTm 1) (h : localEstimate y) :
    unitContext ⊢[PRAAx] integerRange y (Path.tailIndex cutoff y) := by
  let s := ordinary y
  let r := s.actual cutoff y
  let L := r.initialLength s.W s.D s.c (s.level cutoff y)
  let g := r.observation L
  let j := Path.tailIndex cutoff y
  let t := r.tailOrder
  let G := r.cofinalGuard t
  let order := movingOrder t
  let J := RHContourQuery.lift r.w.J
  have hN : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left _ _
  have large := r.cofinal_large t
  have near := of_local_scalar r.movingInputs order G (r.cofinal_source t) large h
  obtain ⟨hd,hq,hJ,ht⟩ := r.moving_fields L
  ipra_rcases s.tail_floor (Γ := unitContext) cutoff y as ⟨floor,power⟩
  have mesh := (s.fixed_budget (Γ := unitContext) cutoff y).andE₂.andE₂
  have guards := r.interval_guards t j L hN floor
  exact NearRowsMeshTransfer.of_near_row g r.movingInputs order J G hd hq hJ ht large near
    x (s.stage cutoff y) (s.precision cutoff y) r.κ j L (s.center_data cutoff y hN) mesh power guards

theorem rh_of_local_scalars (first : localEstimate cutoff) (second : localEstimate (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_integer_ranges _ _ (integers_of_local cutoff first) (integers_of_local (two*cutoff) second)

#print axioms integers_of_local
#print axioms rh_of_local_scalars

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
