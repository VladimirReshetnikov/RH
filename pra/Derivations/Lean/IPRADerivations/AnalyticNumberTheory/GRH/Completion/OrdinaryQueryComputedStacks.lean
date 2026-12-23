import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySelectedGraph
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexStackLive

/-! # An ordinary criterion in terms of the two local stacks

The same four polynomials determine the local correction ratios and
the scaled multiplication action. The three nonvanishing tests apply
at every prime in range. At each required threshold one may test the
changed columns directly or use a lattice for the mixed determinant.
-/

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RHEndpointUnit (cutoff)
open RationalLocalLattice (scaledLattice)
open RationalPrimeValuation (nonzero)
open RationalProductValues (nonzero_of_power)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open TerminalDeterminantProduct (atThresholds)
open TerminalIndexNorm (Stacks mixedAction twistInput)
open TerminalIndexSplit (scalar)
open TerminalIndexStack (graphTests powerBasis)
open TerminalSourceCredit (count)
open SpreadRamifiedIndex (OrbitWitness)

namespace TerminalIndexNorm.Stacks

/-- Both tests only read the field and dimensions of the original data. -/
def integralityAt (b : Stacks) (E : TerminalCorrectedGram.Data 1)
    (W R r p : PTm 1) (Ω : Set (Fm PTm 1)) (u : ZT 1) :=
  let d := TerminalThetaPolynomial.degree (pred E.degree)
  let A := inst2 b.left p (var 0)
  let B := inst2 b.right p (var 0)
  let X := inst2 b.leftAux p (var 0)
  let Y := inst2 b.rightAux p (var 0)
  graphTests E p (scalar p (-u)) W R r d A B X Y ∈ Ω ∨
    scaledLattice p (mixedAction E r W R d A B X Y) E.degree (ZT.ofNat (two*r)*u) ∈ Ω

end TerminalIndexNorm.Stacks

namespace OrdinaryInvolutionBounded

def computedTests (q : Request) (m P e : PTm 1) (ξ : OrbitWitness) (C i u : PTm 1)
    (b : Stacks) (Ω : Set (Fm PTm 1)) : Prop :=
  let w := unitOrbit q m P e ξ C
  let E := selectedField q w
  let f := b.build E
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let r := w.selectedRank s t I
  let z := principalData q q.tailOrder (succ m)
  let Q := scalarPower (E.q r) (succ P)
  let N := count z + succ (denominatorOf Q)
  let H := E.degree * succ P
  let J := twistInput z (succ P) (w.scheduledSteps s t I) w.maps.width E f.gamma f.volume
    (powerBasis E.degree)
  orbitAt q (sizedFrame m P e ξ) ∈ Ω ∧
  unitColumnTests q m P e ξ C (twistRows q w f.gamma f.volume) i u ∈ Ω ∧
    ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
      b.factorTestsAt E p ∈ Ω ∧ atThresholds z Q H r p (J.chart r).combined Ω
        (b.integralityAt E (w.selectedW s t I) w.maps.rows r p Ω)

def computedStacks (y : PTm 1) :=
  let q := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ (m P e : PTm 1) (ξ : OrbitWitness) (C i u : PTm 1) (b : Stacks),
      computedTests q m P e ξ C i u b (theory M x)

theorem twists_of_computed (y : PTm 1) (tests : computedStacks y) : unitTwistNorms y := by
  intro M x gen dom
  obtain ⟨m,P,e,ξ,C,i,u,b,raw,col,locals⟩ := tests M x gen dom
  let q := (ordinary y).actual cutoff y
  let w := unitOrbit q m P e ξ C
  let E := selectedField q w
  let f := b.build E
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let r := w.selectedRank s t I
  let z := principalData q q.tailOrder (succ m)
  let Q := scalarPower (E.q r) (succ P)
  let N := count z + succ (denominatorOf Q)
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply y
  have hm : le one E.degree ∈ theory M x := by
    ipra_derive []
    exact Common.one_le_succ e
  have hQ : nonzero Q ∈ theory M x :=
    (height_of_unit_column q m P e ξ C (twistRows q w f.gamma f.volume) i u hN guard raw col).1
  have hn := ipra_fact [hQ] => nonzero_of_power (Common.one_le_succ P) hQ
  refine ⟨m,P,e,ξ,C,i,u,f.gamma,f.volume,raw,col,
    b.live_of_factors E r N gen rfl hm hn (fun p hi hp => (locals p hi hp).1),?_⟩
  intro p hi hp _ _ localNZ
  have cmp := ipra_fact [hm,localNZ] => b.identities_at E p r hm localNZ
  refine (locals p hi hp).2.mono ?_
  intro v stable
  exact unit_gain_of_selected_tests q m P e ξ C
    (inst2 f.gamma p (var 0)) (inst2 f.volume p (var 0)) p
    (inst2 b.left p (var 0)) (inst2 b.right p (var 0))
    (inst2 b.leftAux p (var 0)) (inst2 b.rightAux p (var 0))
    v hN guard raw hp localNZ cmp stable

theorem rh_of_computed_stacks_at_cutoff (tests : computedStacks cutoff) : RHDerivable :=
  rh_of_unit_twists_at_cutoff (twists_of_computed cutoff tests)

#print axioms twists_of_computed
#print axioms rh_of_computed_stacks_at_cutoff

end OrdinaryInvolutionBounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
