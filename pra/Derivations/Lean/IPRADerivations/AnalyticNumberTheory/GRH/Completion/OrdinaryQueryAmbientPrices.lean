import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAmbientSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPricedSource

/-! # Separate the original Gaussian moments from the selected determinant

At each request the three moment estimates use the original normalized
Gaussian table. The price tests use the actual projection after clearing.
The first reduction works for any permitted shape. The final criterion
specializes to paired copies of the stage-zero cell. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open RHEndpointUnit (cutoff)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request) (N K : PTm 1)

def ambientTests :=
  u.inputMoments r ⋏ (u.preparedInput r).priceTests r N K

def pricedInput := (u.preparedInput r).withPrices r N K

theorem generated_of_ambient (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (shape : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.sourceShape r)
    (power : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one u.data.frame.power)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.ambientTests r N K) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.pricedInput r N K).generatedTests r :=
  (u.preparedInput r).generated_of_priced r N K hN (u.prepared_raw r shape power)
    (u.inputs_of_ambient r hN h.andE₁) h.andE₂

structure Parameters where
  extraCopies : PTm 1
  limit : PTm 1
  precision : PTm 1

variable (p : Parameters) (y : PTm 1)

def ambientAt : Prop :=
  let R := (supplied y).actual cutoff y
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] (u.seeded R p.extraCopies).ambientTests R p.limit p.precision

theorem at_ambient (h : u.ambientAt p y) :
    let R := (supplied y).actual cutoff y
    ((u.seeded R p.extraCopies).pricedInput R p.limit p.precision).generatedAt y := by
  intro R
  exact (u.seeded R p.extraCopies).generated_of_ambient R p.limit p.precision (le_add_left _ _)
    (u.seeded_shape R p.extraCopies) (Common.one_le_succ u.data.frame.power) h

#print axioms generated_of_ambient
#print axioms at_ambient

end GaussianWitness

theorem rh_of_ambient_prices (u v : GaussianWitness) (p q : GaussianWitness.Parameters)
    (h : u.ambientAt p cutoff) (k : v.ambientAt q (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_generated_source _ _ (u.at_ambient p cutoff h) (v.at_ambient q (two*cutoff) k)

#print axioms rh_of_ambient_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
