import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPricedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimeChecks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAdjustedPrices

/-! # The ordinary Gaussian source with all local price inequalities paid

Start with a filling having one nonzero entry. The supply guard
provides the hypotheses for the far cutoff. Scaling the filling
does not change the local source tests or the global moment inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadRamifiedIndex (RegularWitness)
open TerminalGainArchCofinal (level)
open private copyPrices install raw_install inputs_install projection_install from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPricedSource

variable (u : GaussianWitness) (r : Request) (N K : PTm 1)

def adjustedTests :=
  let g := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  g.adjustedTests S (movingOrder r.tailOrder) (fieldDiscriminant S) N K

def withAdjustment :=
  let g := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  install u (g.adjustedFrame S (movingOrder r.tailOrder) (fieldDiscriminant S))

theorem raw_withAdjustment : (u.withAdjustment r).rawSource r = u.rawSource r := by
  unfold withAdjustment
  exact raw_install u r _

theorem inputs_withAdjustment : (u.withAdjustment r).globalInputs r = u.globalInputs r := by
  unfold withAdjustment
  exact inputs_install u r _

private theorem copy_adjusted (w : RegularWitness) :
    let S := r.movingInputs
    let a := w.adjustedFrame S (movingOrder r.tailOrder) (fieldDiscriminant S)
    copyPrices w a = a := rfl

theorem prices_of_adjusted {i k : PTm 1}
    (raw : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.rawSource r)
    (live : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.data.liveFilling i k)
    (tests : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.adjustedTests r N K) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.withAdjustment r).priceTests r N K := by
  let g := projected r ((u.generated r).weighted.model r)
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  have hm : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one g.M := raw.andE₁
  have ok := valid_source S t g.M (level S cutoffCoordinate t D) (query_modulus r)
    (r.supply_sources r.tailOrder) Prf.hyp0.andE₁.andE₂ hm
  simp only [priceTests, withAdjustment, projection_install, copy_adjusted]
  exact g.priced_of_adjusted S t D N K ok live tests

theorem generated_of_adjusted {i k : PTm 1}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (raw : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.rawSource r)
    (inputs : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.globalInputs r)
    (live : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.data.liveFilling i k)
    (tests : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.adjustedTests r N K) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] ((u.withAdjustment r).withPrices r N K).generatedTests r :=
  (u.withAdjustment r).generated_of_priced r N K hN
    ((u.raw_withAdjustment r).symm ▸ raw) ((u.inputs_withAdjustment r).symm ▸ inputs)
    (u.prices_of_adjusted r N K raw live tests)

#print axioms raw_withAdjustment
#print axioms inputs_withAdjustment
#print axioms prices_of_adjusted
#print axioms generated_of_adjusted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
