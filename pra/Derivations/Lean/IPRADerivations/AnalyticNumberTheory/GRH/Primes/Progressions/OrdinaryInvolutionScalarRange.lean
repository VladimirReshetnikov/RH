import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMovingTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMeshBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionIntervalGuards

/-! The integer interval attached to the corrected Taylor opening
can be priced using the moving scalar bound. Its starting exponent
only uses the original chart and the two arithmetic moduli. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open NearRowsMeshTransfer (interval)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHContourTailGrid (x)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)}

namespace OrdinaryInvolutionBounded.Parameters

variable (s : Parameters) (N y M : PTm 1)

def scalarRange :=
  let r := s.actual N y
  let L := r.initialLength s.W s.D s.c (s.level N y)
  interval (scalarAtCutoff11 r.movingInputs (movingOrder r.tailOrder) M) (Path.tailIndex N y) L x

theorem integers_of_scalar (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let r := s.actual N y
    ([r.cofinalGuard r.tailOrder] ⊢[PRAAx] le one M) →
    (Γ ⊢[PRAAx] s.scalarRange N y M) →
    (Γ ⊢[PRAAx] s.integers N y (Path.tailIndex N y)) := by
  intro r hM scalar
  let L := r.initialLength s.W s.D s.c (s.level N y)
  let g := r.observation L
  let j := Path.tailIndex N y
  let t := r.tailOrder
  obtain ⟨hd,hq,hJ,ht⟩ := r.moving_fields L
  ipra_rcases s.tail_floor (Γ := Γ) N y as ⟨floor,power⟩
  have mesh := (s.fixed_budget (Γ := Γ) N y).andE₂.andE₂
  have guards := r.interval_guards t j L hN floor
  exact NearRowsMeshTransfer.of_scalar g r.movingInputs (movingOrder t) (RHContourQuery.lift r.w.J)
    M (r.cofinalGuard t) hd hq hJ ht (r.cofinal_source t) (r.cofinal_large t) hM
    x (s.stage N y) (s.precision N y) r.κ j L (s.center_data N y hN) mesh power guards scalar

theorem range_of_guarded (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let r := s.actual N y
    ([r.cofinalGuard r.tailOrder] ⊢[PRAAx]
      scalarAtCutoff11 r.movingInputs (movingOrder r.tailOrder) M) →
    (Γ ⊢[PRAAx] s.scalarRange N y M) := by
  intro r row
  let L := r.initialLength s.W s.D s.c (s.level N y)
  let j := Path.tailIndex N y
  have guards := r.interval_guards r.tailOrder j L hN (s.tail_floor N y).andE₁
  exact NearRowsMeshTransfer.from_guard _ _ j L x guards row

#print axioms integers_of_scalar
#print axioms range_of_guarded

end OrdinaryInvolutionBounded.Parameters

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
