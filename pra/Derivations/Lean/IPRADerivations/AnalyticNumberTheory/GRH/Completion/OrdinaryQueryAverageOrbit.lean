import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAverageMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCompressionSource

/-! # Construct the ordinary orbit from a range and a column Gram equation

Use the same compression at both factors and all coordinate seeds.
Only the normalized input is tested. Clearing the source on its
local bases leaves that input unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)

variable (u : GaussianWitness) (r : Request)

def averageInput := averageTests r u.data (u.generated r).W u.s

def averageProjection := (u.cleared r).compressedProjection r

theorem conditions_of_average (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (ref : u.reference = true)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.averageInput r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.compressionConditions r (u.generated r).W := by
  dsimp only [compressionConditions]
  rw [ref]
  let W := (u.generated r).W
  have tests := compressionTests_of_average r u.data u.clock W u.s hN h
  have sums := compressionSums_of_traces r u.data true u.clock W u.s hN tests.andE₂.andE₂
  dsimp only [compressionTests] at tests
  exact .andI tests.andE₁ (.andI tests.andE₂.andE₁
    (.andI sums (moment_of_average r u.data W u.s hN h)))

theorem orbit_of_average (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (shape : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.sourceShape r)
    (power : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one u.data.frame.power)
    (ref : u.reference = true)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.averageInput r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.averageProjection r).orbit.orbitData r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs) :=
  (u.cleared r).orbit_of_compression r hN (u.raw_of_shape r shape power)
    (u.cleared_compression r (u.conditions_of_average r hN ref h))

#print axioms conditions_of_average
#print axioms orbit_of_average

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
