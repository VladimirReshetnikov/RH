import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnsignedAddresses

/-! # The ordinary determinant argument with unsigned response estimates

One square root of −1 supplies the sign in both libraries. Form the
signed plan before computing its fees, rank, precision and mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 7700000
set_option maxRecDepth 119000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.RationalMonicProductResidual (imaginaryUnit)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryMovingTrace (Frame)
open RHEndpointUnit (cutoff)

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b J L V L' V' : PTm 1)

def unsignedTests (M : PRAModel) (z : M.V) :=
  let h := a.onLifts q b L V L' V'
  let p := (a.withScalar q J).onLifts q b L V L' V'
  imaginaryUnit a.polynomial J (succ a.degreeIndex) ∈ theory M z ∧
    p.fixedTests q b M z ∧ ∃ (f : Frame) (extra refinement : PTm 1),
    let r := p.signCost q b J h.left + p.signCost q b J h.right + refinement
    p.unsignedTest q b J extra r M z f h.left L V ∧
    p.unsignedTest q b J extra r M z f h.right L' V'

theorem classes_of_unsigned
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.unsignedTests q b J L V L' V' M z) :
    (a.withScalar q J).classTests q b L V L' V' M z := by
  let h := a.onLifts q b L V L' V'
  let p := (a.withScalar q J).onLifts q b L V L' V'
  obtain ⟨square,fixed,f,e,t,tests⟩ := checks
  let r := p.signCost q b J h.left + p.signCost q b J h.right + t
  refine ⟨fixed,f,e,r,?_,?_⟩
  · exact p.lift_of_unsigned q b J e r f h.left L V hN guard fixed.2.1 square
      (of_derivation .nil (le_trans (le_add_right _ _) (le_add_right _ _))) tests.1
  · exact p.lift_of_unsigned q b J e r f h.right L' V' hN guard fixed.2.1 square
      (of_derivation .nil (le_trans (le_add_left _ _) (le_add_right _ _))) tests.2

end PoolPlan

theorem rh_of_unsigned_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (J L V L' V' : PTm 1), a.unsignedTests rankRequest b J L V L' V' M z) :
    RHDerivable := by
  apply rh_of_lift_plans
  intro M z gen hx b hb cover
  have dom : dominates M z := by
    intro k
    have h := hx k
    rw [inst1_var,inst1_var] at h
    exact h
  obtain ⟨a,J,L,V,L',V',checks⟩ := plans M z gen hx b hb cover
  exact ⟨a.withScalar rankRequest J,L,V,L',V',a.classes_of_unsigned rankRequest b J L V L' V'
    (le_add_left _ _) (dom.ordinary_supply cutoff) checks⟩

#print axioms PoolPlan.classes_of_unsigned
#print axioms rh_of_unsigned_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
