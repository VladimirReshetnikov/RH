import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrderBudget

/-! # An ordinary RH criterion with two mesh choices

Fix the rank and dimension at one, the degree at the clearing power,
and the prime cutoff just past the exceptional prime. What remains
is to prove the signed sum comparison at suitable positive meshes and any admissible horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RHEndpointUnit (cutoff)
open TerminalRateHeckeBudget (cofinal_rank_bounds)

def weightedInputs (u : PTm 1) :=
  let q := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
    ∃ M B L, le one M ∈ theory D x ∧ le one B ∈ theory D x ∧
      le (B*orderLimit q M) L ∈ theory D x ∧ weightedTest q M B L ∈ theory D x

theorem sample_rank_positive {Γ : List (Fm PTm 1)} (q : Request) (M : PTm 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    Γ ⊢[PRAAx] le one (sampleSource q M).rank := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  exact (cofinal_rank_bounds s cutoffCoordinate t one (fieldPrime s t) src.andE₁ src.andE₂ high
    (le_refl _)).andE₁

theorem scalar_of_weighted (u : PTm 1) (inputs : weightedInputs u) : scalarInputs u := by
  intro D x gen dom
  let q := (ordinary u).actual cutoff u
  obtain ⟨M,B,L,hm,hb,hl,test⟩ := inputs D x gen dom
  have guard : q.supplyGuard q.tailOrder ∈ theory D x := dom.ordinary_supply u
  have far : le (sampleSource q M).far (sampleSource q M).exceptionPrime ∈ theory D x :=
    And.left (dom.fieldWindow u one)
  have hk := of_derivation (ipra_uses [guard]) (sample_rank_positive q M Prf.hyp0)
  have pos : le one one ∈ theory D x := of_derivation .nil (le_refl _)
  refine ⟨one,one,samplePower q,M,orderLimit q M,pos,pos,?_,?_,hm,?_,
    comparison_of_weighted q M B L guard hk far hb hl test⟩
  · exact of_derivation .nil (mul_le_mul_right one (le_add_right _ _))
  · exact of_derivation .nil (Common.one_le_succ _)
  ipra_derive [far]
  exact le_trans far (le_succ_self _)

theorem rh_of_weighted_inputs_at_cutoff (h : weightedInputs cutoff) : RHDerivable :=
  rh_of_scalar_inputs_at_cutoff (scalar_of_weighted cutoff h)

#print axioms sample_rank_positive
#print axioms scalar_of_weighted
#print axioms rh_of_weighted_inputs_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
