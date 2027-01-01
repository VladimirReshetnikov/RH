import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolAddresses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolLift

/-! # Polynomial plans indexed by a finite list of lift classes

Choose one positive prefix in the generated model before constructing
the two libraries. Both can use every computed lift of every retained
row. Each side chooses its own shifts and polynomial addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 108000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryMovingTrace (Frame)
open RHEndpointUnit (cutoff)

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b L V L' V' : PTm 1)

def classTests (M : PRAModel) (z : M.V) :=
  let p := a.onLifts q b L V L' V'
  p.fixedTests q b M z ∧ ∃ (f : Frame) (extra refinement : PTm 1),
    p.liftTest q b extra refinement M z f p.left L V ∧
    p.liftTest q b extra refinement M z f p.right L' V'

theorem tests_of_classes (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.classTests q b L V L' V' M z) :
    (a.onLifts q b L V L' V').tests q b M z := by
  let p := a.onLifts q b L V L' V'
  have hr : le (p.rank q b) (p.rows q b).columns ∈ theory M z := of_derivation (ipra_uses [guard])
    (framed_lift_ranks q p.grid p.powerIndex p.degreeIndex zero (p.profile q b) hN).andE₁.andE₂.andE₂.andE₂.andE₁
  obtain ⟨fixed,f,e,r,left,right⟩ := checks
  exact ⟨fixed,f,e,r,p.test_of_lifts q b e r f p.left L V hx cover rfl hr left,
    p.test_of_lifts q b e r f p.right L' V' hx cover rfl hr right⟩

end PoolPlan

theorem rh_of_lift_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (L V L' V' : PTm 1), a.classTests rankRequest b L V L' V' M z) :
    RHDerivable := by
  apply rh_of_pool_plans
  intro M z gen dom
  have hx : dominatesAt M z (var 0) := by
    intro k
    rw [inst1_var,inst1_var]
    exact dom k
  obtain ⟨b,hb,cover⟩ := hx.lift_window
  obtain ⟨a,L,V,L',V',checks⟩ := plans M z gen hx b hb cover
  exact ⟨b,_,hb,a.tests_of_classes rankRequest b L V L' V' hx cover
    (le_add_left _ _) (dom.ordinary_supply cutoff) checks⟩

#print axioms PoolPlan.tests_of_classes
#print axioms rh_of_lift_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
