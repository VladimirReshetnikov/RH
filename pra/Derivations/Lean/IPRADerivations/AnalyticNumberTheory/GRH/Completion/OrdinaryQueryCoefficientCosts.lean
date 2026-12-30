import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCostAt

/-! # Ordinary RH from the computed clearing costs

At either relevant threshold the two packed coefficient tables
determine the comparison. No local maps or shift witnesses have
to be supplied. The real column bound and the tests for nonzero
local factors remain unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 8100000
set_option maxRecDepth 66400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianWitness (forGrid)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RHEndpointUnit (cutoff)
open RationalPrimeValuation (nonzero)
open RationalProductValues (nonzero_of_power)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open TerminalDeterminantProduct (atThresholds)
open TerminalIndexNorm (Stacks twistInput)
open TerminalIndexStack (powerBasis)
open TerminalSourceCredit (count)

def coefficientCostTests (q : Request) (m P e K : PTm 1) (a : TerminalTraceGram.Data 1) (C i u : PTm 1)
    (b : Stacks) (Ω : Set (Fm PTm 1)) : Prop :=
  let ξ := framedOrbit q m P e K a
  let w := unitOrbit q m P e ξ C
  let D := selectedField q w
  let f := b.build D
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let r := (forGrid m).measuredRank q
  let z := principalData q q.tailOrder (succ m)
  let Q := scalarPower (D.q r) (succ P)
  let N := count z + succ (denominatorOf Q)
  let τ := w.scheduledSteps s t (fieldDiscriminant s)
  let J := twistInput z (succ P) τ w.maps.width D f.gamma f.volume (powerBasis D.degree)
  unitColumnTests q m P e ξ C (twistRows q w f.gamma f.volume) i u ∈ Ω ∧
    ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
      b.factorTestsAt D p ∈ Ω ∧ atThresholds z Q (D.degree * succ P) r p (J.chart r).combined Ω
        (fun t => costAt q m b D p t ∈ Ω)

theorem costs_of_coset_stacks {M : PRAModel} {x : M.V} (q : Request)
    (m P e K : PTm 1) (a : TerminalTraceGram.Data 1) (C i u : PTm 1) (b : Stacks)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M x)
    (h : cosetStackTests q m P e K a C i u b (theory M x)) :
    coefficientCostTests q m P e K a C i u b (theory M x) := by
  refine ⟨h.1,fun p hi hp => ⟨(h.2 p hi hp).1,(h.2 p hi hp).2.mono ?_⟩⟩
  intro t maps
  exact cost_of_coset_maps q m b _ p t hN guard hp maps

theorem rh_of_coefficient_costs_at_cutoff
    (h : let q := (ordinary cutoff).actual cutoff cutoff
         ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
           ∃ m P e K a C i u b, coefficientCostTests q m P e K a C i u b (theory M x)) :
    RHDerivable := by
  apply rh_of_unit_twists_at_cutoff
  intro M x gen dom
  obtain ⟨m,P,e,K,a,C,i,u,b,col,locals⟩ := h M x gen dom
  let q := (ordinary cutoff).actual cutoff cutoff
  let ξ := framedOrbit q m P e K a
  let w := unitOrbit q m P e ξ C
  let D := selectedField q w
  let f := b.build D
  let r := (forGrid m).measuredRank q
  let z := principalData q q.tailOrder (succ m)
  let Q := scalarPower (D.q r) (succ P)
  let N := count z + succ (denominatorOf Q)
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply cutoff
  have raw := of_derivation (ipra_uses [guard]) (framed_orbit q m P e K a hN)
  have hm : le one D.degree ∈ theory M x := of_derivation .nil (Common.one_le_succ e)
  have hQ : nonzero Q ∈ theory M x :=
    (height_of_unit_column q m P e ξ C (twistRows q w f.gamma f.volume) i u hN guard raw col).1
  have hn := ipra_fact [hQ] => nonzero_of_power (Common.one_le_succ P) hQ
  refine ⟨m,P,e,ξ,C,i,u,f.gamma,f.volume,raw,col,
    b.live_of_factors D r N gen rfl hm hn (fun p hi hp => (locals p hi hp).1),?_⟩
  intro p hi hp _ _ localNZ
  have cmp := ipra_fact [hm,localNZ] => b.identities_at D p r hm localNZ
  refine (locals p hi hp).2.mono ?_
  intro t test
  exact coefficient_twist_gain q m P e K a C p
    (inst2 f.gamma p (var 0)) (inst2 f.volume p (var 0)) b t hN guard hp localNZ cmp test

#print axioms costs_of_coset_stacks
#print axioms rh_of_coefficient_costs_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
