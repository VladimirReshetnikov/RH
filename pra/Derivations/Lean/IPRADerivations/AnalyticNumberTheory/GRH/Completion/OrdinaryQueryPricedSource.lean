import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGlobalInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPricedConstants

/-! # The ordinary Gaussian source with computed determinant prices

Install only the trace frame, the local coefficient exponents and
the inverse weight. Source data and both seed matrices are unchanged.
The local tests still use the unnormalized source. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open SpreadRamifiedIndex (RegularWitness)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)

variable (u : GaussianWitness) (r : Request) (N K : PTm 1)

def priceTests :=
  let g := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  g.pricedTests S (movingOrder r.tailOrder) (fieldDiscriminant S) N K

private def copyPrices (w p : RegularWitness) : RegularWitness :=
  { w with frame := { p.frame with power := w.frame.power }
           prices := p.prices, inverseWeight := p.inverseWeight }

private def install (v : RegularWitness) : GaussianWitness :=
  { u with data := copyPrices u.data v }

def withPrices : GaussianWitness :=
  let g := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let p := (g.priced S t D N K).computedConstants S t D N
  u.install p

private theorem raw_install (p : RegularWitness) :
    (u.install p).rawSource r = u.rawSource r := by
  simp only [rawSource, copyPrices, install, generated, projected, onGroup, WeightedWitness.model, localWitness,
    withSeeds, weighted, RegularWitness.gaussian, RegularWitness.gaussianModels, axisArgs,
    SpreadRamifiedIndex.OrbitWitness.sourceShape, RegularWitness.orbit]

theorem raw_withPrices : (u.withPrices r N K).rawSource r = u.rawSource r := by
  unfold withPrices
  exact u.raw_install r _

private theorem inputs_install (p : RegularWitness) :
    (u.install p).globalInputs r = u.globalInputs r := rfl

theorem inputs_withPrices : (u.withPrices r N K).globalInputs r = u.globalInputs r := by
  unfold withPrices
  exact u.inputs_install r _

private theorem projection_install (p : RegularWitness) :
    projected r (((u.install p).generated r).weighted.model r) =
      copyPrices (projected r ((u.generated r).weighted.model r)) p := by
  simp only [copyPrices, install, generated, projected, onGroup, WeightedWitness.model, localWitness,
    withSeeds, weighted, RegularWitness.gaussian, RegularWitness.gaussianModels, axisArgs]

private theorem copy_computed (w : RegularWitness) :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let D := fieldDiscriminant S
    let p := (w.priced S t D N K).computedConstants S t D N
    copyPrices w p = p := rfl

theorem determinant_of_priced (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (raw : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.rawSource r)
    (inputs : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.globalInputs r)
    (prices : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.priceTests r N K) :
    let g := projected r (((u.withPrices r N K).generated r).weighted.model r)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] g.determinantTests r.movingInputs (movingOrder r.tailOrder)
      (fieldDiscriminant r.movingInputs) := by
  intro g
  let p := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  have eq : g = (p.priced S t D N K).computedConstants S t D N := by
    simp only [g, p, S, t, D, withPrices, projection_install, copy_computed]
  rw [eq]
  have disc := field_of_supply r r.tailOrder hN
  exact p.determinant_of_priced S t D N K (query_modulus r) (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ (.andI disc.andE₁ disc.andE₂.andE₁)
    (u.orbit_of_inputs r hN raw inputs) prices

theorem global_of_priced (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (raw : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.rawSource r)
    (inputs : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.globalInputs r)
    (prices : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.priceTests r N K) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.withPrices r N K).globalTests r := by
  have det := u.determinant_of_priced r N K hN raw inputs prices
  rw [← u.inputs_withPrices r N K] at inputs
  dsimp only [globalInputs] at inputs
  ipra_rcases inputs as ⟨ranks,left,right,gram,bound⟩
  exact .andI ranks (.andI left (.andI right (.andI gram (.andI bound det))))

theorem generated_of_priced (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (raw : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.rawSource r)
    (inputs : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.globalInputs r)
    (prices : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.priceTests r N K) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.withPrices r N K).generatedTests r :=
  .andI ((u.raw_withPrices r N K).symm ▸ raw) (u.global_of_priced r N K hN raw inputs prices)

#print axioms raw_withPrices
#print axioms inputs_withPrices
#print axioms determinant_of_priced
#print axioms global_of_priced
#print axioms generated_of_priced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
