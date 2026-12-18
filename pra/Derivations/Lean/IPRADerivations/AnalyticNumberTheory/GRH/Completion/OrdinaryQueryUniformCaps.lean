import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUniformSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPricedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformCaps

/-! # Signed prices for the ordinary source

The updated frame includes both logarithmic prices and takes
zero finite correction rows. It preserves the source and all
global measurement checks. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadRamifiedIndex (RegularWitness)
open TerminalRateClearing (exact_scale)
open private copyPrices install raw_install inputs_install projection_install from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPricedSource

variable (u : GaussianWitness) (r : Request) (K : PTm 1)

def uniformCaps :=
  let g := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  g.uniformCaps S (movingOrder r.tailOrder) (fieldDiscriminant S) K

def withUniformQuote :=
  let g := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  install u (g.uniformQuote S (movingOrder r.tailOrder) (fieldDiscriminant S) K)

theorem raw_withUniformQuote :
    (u.withUniformQuote r K).rawSource r = u.rawSource r := by
  unfold withUniformQuote
  exact raw_install u r _

theorem inputs_withUniformQuote :
    (u.withUniformQuote r K).globalInputs r = u.globalInputs r := by
  unfold withUniformQuote
  exact inputs_install u r _

private theorem copy_uniform (w : RegularWitness) :
    let S := r.movingInputs
    let q := w.uniformQuote S (movingOrder r.tailOrder) (fieldDiscriminant S) K
    copyPrices w q = q := rfl

theorem uniform_of_caps (raw : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.rawSource r)
    (tests : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.uniformCaps r K) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.withUniformQuote r K).uniformTests r := by
  let g := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  have hm : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one g.M := raw.andE₁
  have sources := r.supply_sources r.tailOrder
  have hd := (exact_scale S cutoffCoordinate t g.M sources.andE₁ sources.andE₂
    Prf.hyp0.andE₁.andE₂ hm).andE₁
  simp only [uniformTests,withUniformQuote,projection_install,copy_uniform]
  exact g.uniform_of_caps S t (fieldDiscriminant S) K hd raw.andE₂.andE₁ tests

theorem orbit_of_caps (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (raw : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.rawSource r)
    (inputs : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.globalInputs r)
    (tests : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.uniformCaps r K) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r ((u.withUniformQuote r K).uniformOrbit r) :=
  (u.withUniformQuote r K).orbit_of_uniform r hN
    ((u.raw_withUniformQuote r K).symm ▸ raw) ((u.inputs_withUniformQuote r K).symm ▸ inputs)
    (u.uniform_of_caps r K raw tests)

#print axioms uniform_of_caps
#print axioms orbit_of_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
