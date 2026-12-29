import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryEndpointSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySharedClock

/-! # The ordinary RH test at the determinant's own mesh

Only the lower logarithm mesh remains to be chosen. The horizon and
all prime weights come from the chosen pair. The local loss covers
both endpoint errors before the prime sum is read by place. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RHEndpointUnit (cutoff)

def placeInputs (u : PTm 1) :=
  let q := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
    ∃ M, le one M ∈ theory D x ∧
      let c := (orderPair q M).factors.price q
      placeTest q M c.mesh c.horizon ∈ theory D x

theorem weighted_of_place_inputs (u : PTm 1) (inputs : placeInputs u) : weightedInputs u := by
  intro D x gen dom
  let q := (ordinary u).actual cutoff u
  obtain ⟨M,hm,test⟩ := inputs D x gen dom
  let w := (orderPair q M).factors
  let c := w.price q
  have guard : q.supplyGuard q.tailOrder ∈ theory D x := dom.ordinary_supply u
  have far : le (sampleSource q M).far (sampleSource q M).exceptionPrime ∈ theory D x :=
    And.left (dom.fieldWindow u one)
  have clock := of_derivation (ipra_uses [guard]) (w.price_window q Prf.hyp0)
  simp only [mem_and_iff] at clock
  obtain ⟨positive,mesh,range,_⟩ := clock
  have paid := all_endpoints_paid q M c.mesh c.horizon guard hm far mesh range
  refine ⟨M,c.mesh,c.horizon,hm,positive,range,?_⟩
  ipra_derive [paid,test]
  exact weighted_of_places q M c.mesh c.horizon paid test

theorem rh_of_place_inputs_at_cutoff (h : placeInputs cutoff) : RHDerivable :=
  rh_of_weighted_inputs_at_cutoff (weighted_of_place_inputs cutoff h)

#print axioms weighted_of_place_inputs
#print axioms rh_of_place_inputs_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
