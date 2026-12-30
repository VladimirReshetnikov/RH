import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDefaultGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseAllowance

/-! # The phase product at a single cutoff

For any positive power the supply hypothesis gives the rank tests and
local comparisons. The remaining condition compares the multiplier
with the chosen lift using the grid reserve and the outside divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open RHEndpointUnit (cutoff)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_refl)
open RationalPrimeValuation (nonzero)

theorem GaussianWitness.phase_product {D : PRAModel} {t : D.V} (u : GaussianWitness)
    (q : Request) (e : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D t) (he : le one e ∈ theory D t)
    (price : u.phasePrice q e ∈ theory D t) :
    let w := u.phaseOrbit q
    let Q := multiply (u.phaseQuotient q e) (u.phaseMultiplier q e)
    productComparison q (u.phaseRank q) w.frame.trace.columns e w.M Q (theory D t) := by
  intro w Q
  have bound : (nonzero Q ⋏ shortProductBound q (u.phaseRank q) w.frame.trace.columns e Q)
      ∈ theory D t := by
    ipra_derive [guard,price]
    exact u.phase_bound q e hN guard price
  obtain ⟨nz,cap⟩ := mem_and_iff.mp bound
  refine ⟨u.phase_ranks q e hN guard he,nz,cap,?_⟩
  intro p hp _
  refine ⟨u.phaseQuotient q e,u.phaseMultiplier q e,of_derivation .nil (rationalEq_refl _),?_⟩
  ipra_derive [guard,hp]
  exact u.phase_quotient_split q e hN guard hp

theorem rh_of_phase_price_at_cutoff
    (h : let s := (ordinary cutoff).actual cutoff cutoff
         ∀ (D : PRAModel) (t : D.V), Generated D t → dominates D t →
           ∃ j d : PTm 1, (GaussianWitness.forGrid j).phasePrice s (succ d) ∈ theory D t) :
    RHDerivable := by
  apply rh_of_short_products_at_cutoff
  intro D t gen dom
  let s := (ordinary cutoff).actual cutoff cutoff
  obtain ⟨j,d,price⟩ := h D t gen dom
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) s.N := le_add_left _ _
  exact ⟨_,_,_,_,_,(GaussianWitness.forGrid j).phase_product s (succ d) hN
    (dom.ordinary_supply cutoff) (of_derivation .nil (Common.one_le_succ d)) price⟩

#print axioms GaussianWitness.phase_product
#print axioms rh_of_phase_price_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
