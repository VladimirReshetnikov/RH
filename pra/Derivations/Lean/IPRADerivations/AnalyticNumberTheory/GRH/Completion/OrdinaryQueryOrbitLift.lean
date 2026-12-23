import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftRanks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormPlaces

/-! # One powered norm from a selected family of translates

Install the selected basis in both trace tables before forming the fixed
algebraic determinant. The index, the two correction rows and the height
test then use the same column counts and norm power at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalCorrectedProducer (Input)
open TerminalDeterminantProduct (activePairs inactiveChecks chartHeightTest)
open TerminalLatticeSample (fixed)
open TerminalJoinNearBound (base farCutoff)
open TerminalLongFormBudget (rankFactor)
open TerminalSourceCredit (count)

/-- The determinant is fixed before evaluation at a prime. The two
signed rows may vary with the local twist at that prime. -/
structure LiftRows where
  basis : PTm 2
  gamma : ZB
  volume : ZB

def orbitLiftInput (q : Request) (w : OrbitWitness) (J : LiftRows) : Input :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let e := (w.withBasis s t I).frame
  let r := w.selectedRank s t I
  TerminalIndexNorm.input (principalData q q.tailOrder w.M) w.frame.power (w.scheduledSteps s t I)
    w.maps.width J.gamma J.volume (fixed e.trace e.cut r) J.basis

theorem orbit_lift_columns (q : Request) (w : OrbitWitness) (J : LiftRows) :
    (orbitLiftInput q w J).field.columnCount = w.frame.trace.columns := rfl

theorem orbit_lift_index (q : Request) (w : OrbitWitness) (J : LiftRows) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    let a := (orbitLiftInput q w J).chart (w.selectedRank s t I)
    a.index = TerminalIndexTable.table (principalData q q.tailOrder w.M) a.power
      (w.scheduledSteps s t I*w.maps.width) := rfl

/-- The number of selected rows charged at active primes is positive.
The chart auxiliary count has a common bound fixed by the target width. -/
theorem orbit_lift_widths {Γ : List (Fm PTm 1)} (q : Request) (w : OrbitWitness) (J : LiftRows)
    (ranks : Γ ⊢[PRAAx] liftRanks q w)
    (degree : Γ ⊢[PRAAx] le one (orbitLiftInput q w J).field.degree) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let r := w.selectedRank s t (fieldDiscriminant s)
    let f := orbitLiftInput q w J
    let a := f.chart r
    let K := rankFactor (farCutoff s cutoffCoordinate t) (base s cutoffCoordinate t)
    Γ ⊢[PRAAx] le one f.field.columnCount ⋏ le one (a.clearing*r) ⋏
      le (K*a.auxiliary) r ⋏ le a.auxiliary (quo f.field.columnCount (K+one)) := by
  intro s t r f a K
  dsimp only [liftRanks] at ranks
  ipra_rcases ranks as ⟨_,_,hr,rv,_,hP,_,aux⟩
  have pos := Common.one_le_mul _ _ degree hP
  exact .andI (le_trans hr rv) (.andI (Common.one_le_mul _ _ pos hr) aux)

def orbitLiftTests (q : Request) (w : OrbitWitness) (J : LiftRows) (Ω : Set (Fm PTm 1)) : Prop :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let r := w.selectedRank s t I
  let f := orbitLiftInput q w J
  let a := f.chart r
  let Q := scalarPower (f.field.q r) f.power
  let z := principalData q q.tailOrder w.M
  let N := count z + succ (denominatorOf Q)
  le one f.field.degree ∈ Ω ∧
    (nonzero Q ⋏ chartHeightTest s t w.M I Q r f.field.columnCount a) ∈ Ω ∧
    activePairs a z Q r N Ω ∧ inactiveChecks z Q a.clearing r N a.combined Ω

theorem lift_of_orbit_tests {M : PRAModel} {x : M.V} (q : Request) (w : OrbitWitness) (J : LiftRows)
    (ranks : liftRanks q w ∈ theory M x)
    (tests : orbitLiftTests q w J (theory M x)) :
    liftData q (theory M x) := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let r := w.selectedRank s t I
  let f := orbitLiftInput q w J
  let T := w.scheduledSteps s t I*w.maps.width
  obtain ⟨degree,arch,active,inactive⟩ := tests
  exact ⟨w.M,scalarPower (f.field.q r) f.power,r,w.frame.trace.columns,w.maps.width,T,f.chart r,
    ranks.1,ranks.2.1,ranks.2.2.1,ranks.2.2.2.1,ranks.2.2.2.2.1,
    degree,ranks.2.2.2.2.2.1,ranks.2.2.2.2.2.2.1,arch.1,arch.2,
    orbit_lift_index q w J,active,inactive⟩

theorem lift_norms_of_coset_tests (y : PTm 1)
    (tests : let q := (ordinary y).actual cutoff y
      ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
        ∃ (u : GaussianWitness) (J : LiftRows), orbitLiftTests q (u.cosetProjection q).orbit J (theory M x)) :
    liftNorms y := by
  intro M x gen dom
  let q := (ordinary y).actual cutoff y
  obtain ⟨u,J,h⟩ := tests M x gen dom
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply y
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have ranks := (u.coset_lift_ranks q hN).andE₁
  exact lift_of_orbit_tests q (u.cosetProjection q).orbit J
    (of_derivation (ipra_uses [guard]) ranks) h

#print axioms orbit_lift_columns
#print axioms orbit_lift_index
#print axioms orbit_lift_widths
#print axioms lift_of_orbit_tests
#print axioms lift_norms_of_coset_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
