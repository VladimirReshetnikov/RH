import IPRADerivations.Foundations.GeneratedModels.FirstCoverWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolSize

/-! # Ordinary lifts from two polynomial libraries per side

Use the index table from the computed translate count. The chart
and both sets of local checks use the same fixed powered determinant.
Every positive prefix contains the identity code, so the list
positivity tests impose no separate condition on the model. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 108000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Window)
open NearRowsCofinal (cutoffCoordinate)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame rankCount)
open RHEndpointUnit (cutoff)
open TerminalDeterminantProduct (activePairs inactiveChecks)
open TerminalLatticeSource (integers)

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b : PTm 1)

def places (Ω : Set (Fm PTm 1)) :=
  let r := a.rank q b
  let c := (a.input q b).chart r
  let U := a.value q b
  let Z := principalData q q.tailOrder (succ a.grid)
  let N := a.extent q b
  activePairs c Z U r N Ω ∧ inactiveChecks Z U c.clearing r N c.combined Ω

def fixedTests (M : PRAModel) (z : M.V) :=
  let Ω := theory M z
  integers a.polynomial (succ a.degreeIndex) ∈ Ω ∧
  TerminalEulerRank.test a.polynomial (succ a.degreeIndex) ∈ Ω ∧
  le one a.support ∈ Ω ∧ a.shortTests q b M z ∧ a.fees q b ∈ Ω ∧ a.live q b ∈ Ω ∧
  a.places q b Ω

def tests (M : PRAModel) (z : M.V) :=
  a.fixedTests q b M z ∧ ∃ (f : Frame) (extra refinement : PTm 1),
    a.test q b extra refinement M z f a.left ∧ a.test q b extra refinement M z f a.right

theorem lift (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hb : le one b ∈ theory M z)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.tests q b M z) : liftData q (theory M z) := by
  let w := a.initial q b
  let S := q.movingInputs
  let T := w.scheduledSteps S (movingOrder q.tailOrder) (fieldDiscriminant S)*w.maps.width
  have ranks := of_derivation (ipra_uses [guard])
    (framed_lift_ranks q a.grid a.powerIndex a.degreeIndex zero (a.profile q b) hN).andE₁
  obtain ⟨⟨int,valid,hs,bounds,cost,nz,localTests⟩,f,extra,refinement,l,u⟩ := checks
  have occupied := hx.rank_family.occupied_of_positive hb
  have arch := a.height_of_samples q b extra refinement f gen hx occupied hN guard
    int valid hs l u (a.short_of_tests q b extra refinement gen hx hb guard bounds) cost nz
  exact ⟨succ a.grid,a.value q b,a.rank q b,(a.rows q b).columns,w.maps.width,T,
    (a.input q b).chart (a.rank q b),ranks.1,ranks.2.1,ranks.2.2.1,ranks.2.2.2.1,ranks.2.2.2.2.1,
    of_derivation .nil (Common.one_le_succ a.degreeIndex),ranks.2.2.2.2.2.1,ranks.2.2.2.2.2.2.1,
    arch.1,arch.2,rfl,localTests.1,localTests.2⟩

end PoolPlan

def poolPlans :=
  ∀ (M : PRAModel) (z : M.V), Generated M z → dominates M z →
    ∃ (b : PTm 1) (a : PoolPlan), le one b ∈ theory M z ∧ a.tests rankRequest b M z

theorem rh_of_pool_plans (plans : poolPlans) : RHDerivable := by
  apply rh_of_lift_norms_at_cutoff
  intro M z gen dom
  obtain ⟨b,a,hb,checks⟩ := plans M z gen dom
  have hx : dominatesAt M z (var 0) := by
    intro k
    rw [inst1_var,inst1_var]
    exact dom k
  exact a.lift rankRequest b gen hx hb
    (le_add_left _ _) (dom.ordinary_supply cutoff) checks

/-- The cutoff may be chosen after specifying a finite search bound
depending on that same cutoff. It works simultaneously at all ranks. -/
theorem rh_of_window_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∃ f : PTm 2, ∀ b, le one b ∈ theory M z →
        Window M z (rankComparison codeRows codeIndex) (inst1 (rankCount cutoffCoordinate) (var 0))
          b (var 0) (inst2 f b (var 0)) → ∃ a : PoolPlan, a.tests rankRequest b M z) :
    RHDerivable := by
  apply rh_of_pool_plans
  intro M z gen dom
  have hx : dominatesAt M z (var 0) := by
    intro k
    rw [inst1_var,inst1_var]
    exact dom k
  obtain ⟨f,build⟩ := plans M z gen hx
  obtain ⟨b,hb,win⟩ := (hx.rank_family.labels codeRows codeIndex).window f
  obtain ⟨a,ready⟩ := build b hb win
  exact ⟨b,a,hb,ready⟩

#print axioms PoolPlan.lift
#print axioms rh_of_window_plans
#print axioms rh_of_pool_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
