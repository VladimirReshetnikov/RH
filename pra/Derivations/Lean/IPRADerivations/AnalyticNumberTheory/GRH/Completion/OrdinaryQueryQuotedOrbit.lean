import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUniformSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformCaps

/-! # The orbit with the two scalar estimates computed

The source and its action are independent of the logarithm precision.
Keep the rank and prime tests for the given projection and install the
signed prices only when checking the determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadRamifiedIndex (RegularWitness OrbitWitness)
open TerminalRateClearing (exact_scale)

variable (r : Request) (g : RegularWitness) (K : PTm 1)

def quotedOrbit :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  (g.uniformQuote S t D K).uniformAssembly S t D

theorem check_quoted_orbit
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hq : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two g.projection.span.q)
    (hp : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two g.projection.span.p)
    (orbit : [r.supplyGuard r.tailOrder] ⊢[PRAAx] g.orbit.orbitData r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs))
    (tests : [r.supplyGuard r.tailOrder] ⊢[PRAAx] g.uniformCaps r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs) K) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (quotedOrbit r g K) := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let v := g.uniformQuote S t D K
  have hm : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one g.M := orbit.andE₁.andE₁
  have sources := r.supply_sources r.tailOrder
  have hd := (exact_scale S cutoffCoordinate t g.M sources.andE₁ sources.andE₂
    Prf.hyp0.andE₁.andE₂ hm).andE₁
  have same : v.orbit.orbitData S t D = g.orbit.orbitData S t D := by
    simp only [v,RegularWitness.uniformQuote,RegularWitness.orbit,OrbitWitness.orbitData,
      OrbitWitness.basicData,OrbitWitness.sourceShape,OrbitWitness.matrixData]
  exact check_uniform_orbit r v hN hq hp (same.symm ▸ orbit)
    (g.uniform_of_caps S t D K hd orbit.andE₁.andE₂.andE₁ tests)

#print axioms check_quoted_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
