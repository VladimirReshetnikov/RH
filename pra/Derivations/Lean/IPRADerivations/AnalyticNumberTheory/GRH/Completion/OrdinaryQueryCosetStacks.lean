import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexStackLive

/-! # Local polynomial maps on the computed ordinary selection

Fix the orbit using just a grid size and trace data. A prime can
use its own coefficient maps and shift for the short columns.
The row lattice determines how much of the shift is necessary.
The auxiliary tests and the real column bound still concern
the lifted columns. -/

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
open TerminalIndexSplit (scalar)
open TerminalIndexStack (columnTests powerBasis)
open TerminalSourceCredit (count)

def cosetMapsAt (q : Request) (m : PTm 1) (b : Stacks) (D : TerminalCorrectedGram.Data 1)
    (p : PTm 1) (Ω : Set (Fm PTm 1)) (t : ZT 1) :=
  let u := forGrid m
  let d := TerminalThetaPolynomial.degree (pred D.degree)
  ∃ (E F : PTm 1) (w : ZT 1), u.shiftFits q p t w ∈ Ω ∧
    columnTests D p (scalar p (-w)) (u.measuredColumns q) (u.measuredRows q) (u.measuredRank q)
      d (inst2 b.left p (var 0)) (inst2 b.right p (var 0))
      (inst2 b.leftAux p (var 0)) (inst2 b.rightAux p (var 0)) E F ∈ Ω

def cosetStackTests (q : Request) (m P e K : PTm 1) (a : TerminalTraceGram.Data 1) (C i u : PTm 1)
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
        (cosetMapsAt q m b D p Ω)

theorem rh_of_coset_stacks_at_cutoff
    (h : let q := (ordinary cutoff).actual cutoff cutoff
         ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
           ∃ m P e K a C i u b, cosetStackTests q m P e K a C i u b (theory M x)) :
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
  intro t maps
  exact coset_twist_gain q m P e K a C p
    (inst2 f.gamma p (var 0)) (inst2 f.volume p (var 0))
    (inst2 b.left p (var 0)) (inst2 b.right p (var 0))
    (inst2 b.leftAux p (var 0)) (inst2 b.rightAux p (var 0))
    t hN guard hp localNZ cmp maps

#print axioms rh_of_coset_stacks_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
