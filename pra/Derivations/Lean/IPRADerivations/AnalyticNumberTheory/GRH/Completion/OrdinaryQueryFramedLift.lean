import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDefaultGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrbitLift

/-! # Fixing the ordinary translated columns before choosing the trace data

The request and one natural number m determine the selection at B = m+1.
The field degree and norm power are also entered by their predecessors.
The trace packets can then use the computed matrix in both embeddings. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianWitness (forGrid gridColumns)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open RationalFullRankSolver (fullColumns)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalDeterminantProduct (activePairs inactiveChecks chartHeightTest)
open TerminalSourceCredit (count)

def translatedOrbit (q : Request) (m : PTm 1) : OrbitWitness :=
  ((forGrid m).cosetProjection q).orbit

private def reframe (w : OrbitWitness) (P e L : PTm 1) (a : TerminalTraceGram.Data 1) : OrbitWitness :=
  let b := { a with columns := w.frame.trace.columns, degree := succ e }
  { w with frame := { w.frame with trace := b, cut := L, power := succ P } }

def framedOrbit (q : Request) (m P e L : PTm 1) (a : TerminalTraceGram.Data 1) : OrbitWitness :=
  reframe (translatedOrbit q m) P e L a

private theorem selection_eq (q : Request) (w : OrbitWitness) (P e L : PTm 1) (a : TerminalTraceGram.Data 1) :
    let g := reframe w P e L a
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    g.frame.trace.columns = w.frame.trace.columns ∧ g.scheduledSteps s t I = w.scheduledSteps s t I ∧
    g.selectedRank s t I = w.selectedRank s t I ∧ g.selectedBasis s t I = w.selectedBasis s t I :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem framed_selection (q : Request) (m P e L : PTm 1) (a : TerminalTraceGram.Data 1) :
    let w := translatedOrbit q m
    let g := framedOrbit q m P e L a
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    g.M = succ m ∧ g.maps.width = gridColumns q * two ∧
    g.frame.trace.columns = w.frame.trace.columns ∧ g.scheduledSteps s t I = w.scheduledSteps s t I ∧
    g.selectedRank s t I = w.selectedRank s t I ∧ g.selectedBasis s t I = w.selectedBasis s t I :=
  ⟨rfl,rfl,selection_eq q (translatedOrbit q m) P e L a⟩

private theorem reframe_ranks {Γ : List (Fm PTm 1)} (q : Request) (w : OrbitWitness)
    (P e L : PTm 1) (a : TerminalTraceGram.Data 1) (ranks : Γ ⊢[PRAAx] liftRanks q w) :
    Γ ⊢[PRAAx] liftRanks q (reframe w P e L a) := by
  dsimp only [liftRanks] at ranks
  ipra_rcases ranks as ⟨hB,hd,hr,rv,fit,_,rest⟩
  exact .andI hB (.andI hd (.andI hr (.andI rv (.andI fit (.andI (Common.one_le_succ P) rest)))))

theorem framed_lift_ranks (q : Request) (m P e L : PTm 1) (a : TerminalTraceGram.Data 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let w := translatedOrbit q m
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] liftRanks q (framedOrbit q m P e L a) ⋏
      fullColumns (w.selectedBasis s t I) w.maps.target (w.selectedRank s t I) := by
  intro w s t I
  have facts := (forGrid m).coset_lift_ranks q hN
  exact .andI (reframe_ranks q w P e L a facts.andE₁) facts.andE₂

/-- Only the powered determinant estimate and the two local obligations remain.
All three use the rank of the precomputed translates. -/
def framedLiftTests (q : Request) (m P e L : PTm 1) (a : TerminalTraceGram.Data 1) (J : LiftRows)
    (Ω : Set (Fm PTm 1)) : Prop :=
  let w := framedOrbit q m P e L a
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let r := w.selectedRank s t I
  let f := orbitLiftInput q w J
  let a := f.chart r
  let Q := scalarPower (f.field.q r) f.power
  let z := principalData q q.tailOrder w.M
  let N := count z + succ (denominatorOf Q)
  (nonzero Q ⋏ chartHeightTest s t w.M I Q r f.field.columnCount a) ∈ Ω ∧
    activePairs a z Q r N Ω ∧ inactiveChecks z Q a.clearing r N a.combined Ω

theorem lift_norms_of_framed_tests (y : PTm 1)
    (tests : let q := (ordinary y).actual cutoff y
      ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
        ∃ (m P e L : PTm 1) (a : TerminalTraceGram.Data 1) (J : LiftRows), framedLiftTests q m P e L a J (theory M x)) :
    liftNorms y := by
  intro M x gen dom
  let q := (ordinary y).actual cutoff y
  obtain ⟨m,P,e,L,a,J,h⟩ := tests M x gen dom
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply y
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have ranks := (framed_lift_ranks q m P e L a hN).andE₁
  have degree : le one (succ e) ∈ theory M x := by
    ipra_derive []
    exact Common.one_le_succ _
  exact lift_of_orbit_tests q (framedOrbit q m P e L a) J
    (of_derivation (ipra_uses [guard]) ranks) ⟨degree,h⟩

#print axioms framed_selection
#print axioms framed_lift_ranks
#print axioms lift_norms_of_framed_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
