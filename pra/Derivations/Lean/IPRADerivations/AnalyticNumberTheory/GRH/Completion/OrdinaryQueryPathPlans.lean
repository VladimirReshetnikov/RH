import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPathPool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourcePlans

/-! # The ordinary determinant plan from path estimates

Choose the class frame before computing the polynomial libraries.
The resulting sums pass through the same unsigned and signed
transformations, prices and mesh as any other source columns. -/

set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.RationalMonicProductResidual (imaginaryUnit)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryMovingTrace (Frame)
open RHEndpointUnit (cutoff)
open TerminalLatticeSource (observed)

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b J : PTm 1)

def fromPaths (f : Frame) : PoolPlan :=
  let m := succ a.degreeIndex
  {a with left := a.left.fromPaths q b f m, right := a.right.fromPaths q b f m}

def pathTest (extra refinement : PTm 1) (M : PRAModel) (z : M.V) (f : Frame)
    (y : PoolSide) (G V : PTm 1) :=
  let μ := a.mesh q b extra refinement
  let d := a.rows q b
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero
    {d with generator := observed a.polynomial d.degree μ}
  let c := a.fee q b
  y.pathEstimates q M z w (succ a.grid) c.mesh c.horizon b f a.polynomial μ (a.requested q b extra) J G V

theorem sum_of_path_test (extra refinement : PTm 1) (f : Frame) (y : PoolSide) (G V : PTm 1)
    (gen : Generated M z) (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.pathTest q b J extra refinement M z f y G V) :
    a.sumTest q b J extra refinement M z f (y.fromPaths q b f (succ a.degreeIndex))
      G V := by
  let μ := a.mesh q b extra refinement
  let d := a.rows q b
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero
    {d with generator := observed a.polynomial d.degree μ}
  let c := a.fee q b
  exact y.sums_of_paths q w (succ a.grid) c.mesh c.horizon b f a.polynomial μ
    (a.requested q b extra) J G V gen guard (of_derivation .nil (Common.one_le_succ _)) checks

variable (L V L' V' : PTm 1)

def pathTests (M : PRAModel) (z : M.V) (f : Frame) :=
  let h := a.onLifts q b L (a.sumAddresses q b V) L' (a.sumAddresses q b V')
  let u := (h.fromPaths q b f).fromSums q
  let p := u.withScalar q J
  imaginaryUnit a.polynomial J (succ a.degreeIndex) ∈ theory M z ∧
    p.fixedTests q b M z ∧ ∃ extra refinement : PTm 1,
    let r := p.signCost q b J u.left + p.signCost q b J u.right + refinement
    p.pathTest q b J extra r M z f h.left L V ∧
    p.pathTest q b J extra r M z f h.right L' V'

theorem sums_of_path_tests (f : Frame) (gen : Generated M z) (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.pathTests q b J L V L' V' M z f) :
    (a.fromPaths q b f).sumTests q b J L V L' V' M z := by
  let h := a.onLifts q b L (a.sumAddresses q b V) L' (a.sumAddresses q b V')
  let u := (h.fromPaths q b f).fromSums q
  let p := u.withScalar q J
  obtain ⟨square,fixed,e,t,tests⟩ := checks
  let r := p.signCost q b J u.left + p.signCost q b J u.right + t
  exact ⟨square,fixed,f,e,t,p.sum_of_path_test q b J e r f h.left L V gen guard tests.1,
    p.sum_of_path_test q b J e r f h.right L' V' gen guard tests.2⟩

end PoolPlan

theorem rh_of_path_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (J L V L' V' : PTm 1) (f : Frame), a.pathTests rankRequest b J L V L' V' M z f) :
    RHDerivable := by
  apply rh_of_sum_plans
  intro M z gen hx b hb cover
  have dom : dominates M z := by
    intro k
    have h := hx k
    rw [inst1_var,inst1_var] at h
    exact h
  obtain ⟨a,J,L,V,L',V',f,checks⟩ := plans M z gen hx b hb cover
  exact ⟨a.fromPaths rankRequest b f,J,L,V,L',V',
    a.sums_of_path_tests rankRequest b J L V L' V' f gen (dom.ordinary_supply cutoff) checks⟩

#print axioms PoolPlan.sum_of_path_test
#print axioms PoolPlan.sums_of_path_tests
#print axioms rh_of_path_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
