import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPriceCancellation

/-! # A signed prime comparison sufficient for ordinary RH

The real comparison has been reduced to the two smoothed prime
observations with an explicit allowance. Establishing their signed
bound at the dominating points is still required. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RHEndpointUnit (cutoff)

def centeredInputs (u : PTm 1) :=
  let q := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
    ∃ M, le one M ∈ theory D x ∧ centeredTest q M ∈ theory D x

theorem place_of_centered_inputs (u : PTm 1) (inputs : centeredInputs u) : placeInputs u := by
  intro D x gen dom
  let q := (ordinary u).actual cutoff u
  obtain ⟨M,hm,test⟩ := inputs D x gen dom
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have guard : q.supplyGuard q.tailOrder ∈ theory D x := dom.ordinary_supply u
  have far : le (sampleSource q M).far (sampleSource q M).exceptionPrime ∈ theory D x :=
    And.left (dom.fieldWindow u one)
  refine ⟨M,hm,?_⟩
  ipra_derive [guard,far,test]
  exact place_of_centered q M hN guard far test

theorem rh_of_centered_inputs_at_cutoff (h : centeredInputs cutoff) : RHDerivable :=
  rh_of_place_inputs_at_cutoff (place_of_centered_inputs cutoff h)

#print axioms place_of_centered_inputs
#print axioms rh_of_centered_inputs_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
