import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryEdgePlans
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMatrixEdges

/-! # The ordinary determinant criterion with computed seeds

Each record gives a column label and polynomial matrices along the
ordered paths. Install the selected rational columns as seeds on
both sides before computing the path products and mesh. -/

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

def matrixTests (M : PRAModel) (z : M.V) (f : Frame) :=
  let h := a.onLifts q b L (a.sumAddresses q b V) L' (a.sumAddresses q b V')
  let s := h.fromMatrices q b f
  let u := ((s.fromEdges q b f).fromPaths q b f).fromSums q
  let p := u.withScalar q J
  imaginaryUnit a.polynomial J (succ a.degreeIndex) ∈ theory M z ∧
    p.fixedTests q b M z ∧ ∃ extra refinement : PTm 1,
    let cost := p.edgeCost q b f s.left + p.edgeCost q b f s.right
    let r := p.signCost q b J u.left + p.signCost q b J u.right + (cost + refinement)
    p.matrixTest q b J extra r f h.left L V M z ∧
    p.matrixTest q b J extra r f h.right L' V' M z

theorem edges_of_matrix_tests (f : Frame)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.matrixTests q b J L V L' V' M z f) :
    (a.fromMatrices q b f).edgeTests q b J L V L' V' M z f := by
  let h := a.onLifts q b L (a.sumAddresses q b V) L' (a.sumAddresses q b V')
  let s := h.fromMatrices q b f
  let u := ((s.fromEdges q b f).fromPaths q b f).fromSums q
  let p := u.withScalar q J
  obtain ⟨square,fixed,e,t,tests⟩ := checks
  let cost := p.edgeCost q b f s.left + p.edgeCost q b f s.right
  let r := p.signCost q b J u.left + p.signCost q b J u.right + (cost + t)
  exact ⟨square,fixed,e,t,p.edges_of_matrices q b J e r f h.left L V hN guard tests.1,
    p.edges_of_matrices q b J e r f h.right L' V' hN guard tests.2⟩

end PoolPlan

theorem rh_of_matrix_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (J L V L' V' : PTm 1) (f : Frame), a.matrixTests rankRequest b J L V L' V' M z f) :
    RHDerivable := by
  apply rh_of_edge_plans
  intro M z gen hx b hb cover
  have dom : dominates M z := by
    intro k
    have h := hx k
    rw [inst1_var,inst1_var] at h
    exact h
  obtain ⟨a,J,L,V,L',V',f,checks⟩ := plans M z gen hx b hb cover
  exact ⟨a.fromMatrices rankRequest b f,J,L,V,L',V',f,
    a.edges_of_matrix_tests rankRequest b J L V L' V' f (le_add_left _ _) (dom.ordinary_supply cutoff) checks⟩

#print axioms PoolPlan.edges_of_matrix_tests
#print axioms rh_of_matrix_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
