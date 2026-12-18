import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGlobalInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimeChecks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformWitness

/-! # The ordinary Gaussian source with signed selected-column corrections

The raw source and global measurements are unchanged. Only the fixed
determinant data and the two local column changes use the multipliers. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalGainArchCofinal (level)

variable (u : GaussianWitness) (r : Request)

def uniformTests :=
  let g := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  g.uniformTests S (movingOrder r.tailOrder) (fieldDiscriminant S)

def uniformOrbit :=
  let g := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  g.uniformAssembly S (movingOrder r.tailOrder) (fieldDiscriminant S)

theorem orbit_of_uniform (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (raw : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.rawSource r)
    (inputs : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.globalInputs r)
    (tests : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.uniformTests r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (u.uniformOrbit r) := by
  let g := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  have hm : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one g.M := raw.andE₁
  have ok := valid_source S t g.M (level S cutoffCoordinate t D) (query_modulus r)
    (r.supply_sources r.tailOrder) Prf.hyp0.andE₁.andE₂ hm
  have fields := query_fields r u.data hN
  have disc := field_of_supply r r.tailOrder hN
  exact g.uniform_checked S t D (query_modulus r) (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ (.andI disc.andE₁ disc.andE₂.andE₁) ok
    fields.andE₁.andE₁ fields.andE₂.andE₁ (u.orbit_of_inputs r hN raw inputs) tests

#print axioms orbit_of_uniform

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
