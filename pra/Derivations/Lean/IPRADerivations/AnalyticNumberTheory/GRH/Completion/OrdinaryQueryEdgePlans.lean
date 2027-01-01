import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryEdgeTests

/-! # The ordinary determinant criterion with local matrix comparisons

Compute the path polynomials, add the columns and sign the resulting
coordinates before fixing the mesh. Include the demands of all
intermediate reductions on both sides in that same mesh. -/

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

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b J : PTm 1)

variable (L V L' V' : PTm 1)

def edgeTests (M : PRAModel) (z : M.V) (f : Frame) :=
  let h := a.onLifts q b L (a.sumAddresses q b V) L' (a.sumAddresses q b V')
  let u := ((h.fromEdges q b f).fromPaths q b f).fromSums q
  let p := u.withScalar q J
  imaginaryUnit a.polynomial J (succ a.degreeIndex) ∈ theory M z ∧
    p.fixedTests q b M z ∧ ∃ extra refinement : PTm 1,
    let cost := p.edgeCost q b f h.left + p.edgeCost q b f h.right
    let r := p.signCost q b J u.left + p.signCost q b J u.right + (cost + refinement)
    p.edgeTest q b J extra r f h.left L V M z ∧
    p.edgeTest q b J extra r f h.right L' V' M z

theorem paths_of_edge_tests (f : Frame) (gen : Generated M z)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.edgeTests q b J L V L' V' M z f) :
    (a.fromEdges q b f).pathTests q b J L V L' V' M z f := by
  let h := a.onLifts q b L (a.sumAddresses q b V) L' (a.sumAddresses q b V')
  let u := ((h.fromEdges q b f).fromPaths q b f).fromSums q
  let p := u.withScalar q J
  obtain ⟨square,fixed,e,t,tests⟩ := checks
  let cost := p.edgeCost q b f h.left + p.edgeCost q b f h.right
  let r := p.signCost q b J u.left + p.signCost q b J u.right + (cost + t)
  have paid : ([] : List (Fm PTm 1)) ⊢[PRAAx] le cost r :=
    le_trans (le_add_right _ _) (le_add_left _ _)
  refine ⟨square,fixed,e,cost+t,?_,?_⟩
  · exact p.paths_of_edges q b J e r f h.left L V gen hN guard fixed.2.1
      (of_derivation .nil (le_trans (le_add_right _ _) paid)) tests.1
  · exact p.paths_of_edges q b J e r f h.right L' V' gen hN guard fixed.2.1
      (of_derivation .nil (le_trans (le_add_left _ _) paid)) tests.2

end PoolPlan

theorem rh_of_edge_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (J L V L' V' : PTm 1) (f : Frame), a.edgeTests rankRequest b J L V L' V' M z f) :
    RHDerivable := by
  apply rh_of_path_plans
  intro M z gen hx b hb cover
  have dom : dominates M z := by
    intro k
    have h := hx k
    rw [inst1_var,inst1_var] at h
    exact h
  obtain ⟨a,J,L,V,L',V',f,checks⟩ := plans M z gen hx b hb cover
  exact ⟨a.fromEdges rankRequest b f,J,L,V,L',V',f,
    a.paths_of_edge_tests rankRequest b J L V L' V' f gen (le_add_left _ _) (dom.ordinary_supply cutoff) checks⟩

#print axioms PoolPlan.paths_of_edge_tests
#print axioms rh_of_edge_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
