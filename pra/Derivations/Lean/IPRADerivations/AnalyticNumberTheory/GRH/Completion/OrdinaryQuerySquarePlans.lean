import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMatrixPlans
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySquareEdges

/-! # An ordinary determinant criterion using square samples

Start from square polynomial matrices. The two libraries of rectangular
matrices, the initial columns, and the reduction budget are computed
before the common generator mesh is chosen. -/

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

def squareTests (M : PRAModel) (z : M.V) (f : Frame) :=
  let h := a.onLifts q b L (a.sumAddresses q b V) L' (a.sumAddresses q b V')
  let s := (h.fromSquares q b f).fromMatrices q b f
  let u := ((s.fromEdges q b f).fromPaths q b f).fromSums q
  let p := u.withScalar q J
  imaginaryUnit a.polynomial J (succ a.degreeIndex) ∈ theory M z ∧
    p.fixedTests q b M z ∧ ∃ extra refinement : PTm 1,
    let cost := p.edgeCost q b f s.left + p.edgeCost q b f s.right
    let r := p.signCost q b J u.left + p.signCost q b J u.right + (cost + refinement)
    p.squareTest q b J extra r f h.left L V M z ∧
    p.squareTest q b J extra r f h.right L' V' M z

theorem matrices_of_square_tests (f : Frame)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.squareTests q b J L V L' V' M z f) :
    (a.fromSquares q b f).matrixTests q b J L V L' V' M z f := by
  let h := a.onLifts q b L (a.sumAddresses q b V) L' (a.sumAddresses q b V')
  let s := (h.fromSquares q b f).fromMatrices q b f
  let u := ((s.fromEdges q b f).fromPaths q b f).fromSums q
  let p := u.withScalar q J
  obtain ⟨square,fixed,e,t,tests⟩ := checks
  let cost := p.edgeCost q b f s.left + p.edgeCost q b f s.right
  let r := p.signCost q b J u.left + p.signCost q b J u.right + (cost + t)
  exact ⟨square,fixed,e,t,p.matrices_of_squares q b J e r f h.left L V hN guard tests.1,
    p.matrices_of_squares q b J e r f h.right L' V' hN guard tests.2⟩

end PoolPlan

theorem rh_of_square_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (J L V L' V' : PTm 1) (f : Frame), a.squareTests rankRequest b J L V L' V' M z f) :
    RHDerivable := by
  apply rh_of_matrix_plans
  intro M z gen hx b hb cover
  have dom : dominates M z := by
    intro k
    have h := hx k
    rw [inst1_var,inst1_var] at h
    exact h
  obtain ⟨a,J,L,V,L',V',f,checks⟩ := plans M z gen hx b hb cover
  exact ⟨a.fromSquares rankRequest b f,J,L,V,L',V',f,
    a.matrices_of_square_tests rankRequest b J L V L' V' f (le_add_left _ _) (dom.ordinary_supply cutoff) checks⟩

#print axioms PoolPlan.matrices_of_square_tests
#print axioms rh_of_square_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
