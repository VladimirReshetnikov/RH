import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourcePool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnsignedPlans

/-! # Source sums in the ordinary determinant plan

A library entry contains one polynomial per source row. Use the
computed integer matrix to make the unsigned library and expand the
addresses of the selected columns before signing. Preserve the direct
addresses of all auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.RationalMonicProductResidual (imaginaryUnit)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceRowMajor (prefixAddresses)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryMovingTrace (Frame)
open RHEndpointUnit (cutoff)
open TerminalLatticeSource (observed)

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b J : PTm 1)

def fromSums : PoolPlan :=
  let K := targetCount q
  let m := succ a.degreeIndex
  {a with left := a.left.fromSums q K m, right := a.right.fromSums q K m}

def sumAddresses (V : PTm 1) :=
  prefixAddresses V (a.rank q b) (liftCount b (var 0)) a.support (targetCount q)

def sumTest (extra refinement : PTm 1) (M : PRAModel) (z : M.V) (f : Frame)
    (y : PoolSide) (G V : PTm 1) :=
  let μ := a.mesh q b extra refinement
  let d := a.rows q b
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero
    {d with generator := observed a.polynomial d.degree μ}
  let c := a.fee q b
  y.sumEstimates q M z w (succ a.grid) c.mesh c.horizon b f a.polynomial μ (a.requested q b extra) J G V

theorem unsigned_of_sum_test (extra refinement : PTm 1) (f : Frame) (y : PoolSide) (G V : PTm 1)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.sumTest q b J extra refinement M z f y G V) :
    a.unsignedTest q b J extra refinement M z f (y.fromSums q (targetCount q) (succ a.degreeIndex))
      G (a.sumAddresses q b V) := by
  let μ := a.mesh q b extra refinement
  let d := a.rows q b
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero
    {d with generator := observed a.polynomial d.degree μ}
  let c := a.fee q b
  exact y.unsigned_of_sums q w (succ a.grid) c.mesh c.horizon b f a.polynomial μ
    (a.requested q b extra) J G V guard (of_derivation .nil (Common.one_le_succ _)) rfl checks

variable (L V L' V' : PTm 1)

def sumTests (M : PRAModel) (z : M.V) :=
  let h := a.onLifts q b L (a.sumAddresses q b V) L' (a.sumAddresses q b V')
  let u := h.fromSums q
  let p := u.withScalar q J
  imaginaryUnit a.polynomial J (succ a.degreeIndex) ∈ theory M z ∧
    p.fixedTests q b M z ∧ ∃ (f : Frame) (extra refinement : PTm 1),
    let r := p.signCost q b J u.left + p.signCost q b J u.right + refinement
    p.sumTest q b J extra r M z f h.left L V ∧
    p.sumTest q b J extra r M z f h.right L' V'

theorem unsigned_of_sum_tests (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.sumTests q b J L V L' V' M z) :
    (a.fromSums q).unsignedTests q b J L (a.sumAddresses q b V) L' (a.sumAddresses q b V') M z := by
  let h := a.onLifts q b L (a.sumAddresses q b V) L' (a.sumAddresses q b V')
  let u := h.fromSums q
  let p := u.withScalar q J
  obtain ⟨square,fixed,f,e,t,tests⟩ := checks
  let r := p.signCost q b J u.left + p.signCost q b J u.right + t
  exact ⟨square,fixed,f,e,t,p.unsigned_of_sum_test q b J e r f h.left L V guard tests.1,
    p.unsigned_of_sum_test q b J e r f h.right L' V' guard tests.2⟩

end PoolPlan

theorem rh_of_sum_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (J L V L' V' : PTm 1), a.sumTests rankRequest b J L V L' V' M z) :
    RHDerivable := by
  apply rh_of_unsigned_plans
  intro M z gen hx b hb cover
  have dom : dominates M z := by
    intro k
    have h := hx k
    rw [inst1_var,inst1_var] at h
    exact h
  obtain ⟨a,J,L,V,L',V',checks⟩ := plans M z gen hx b hb cover
  exact ⟨a.fromSums rankRequest,J,L,a.sumAddresses rankRequest b V,L',a.sumAddresses rankRequest b V',
    a.unsigned_of_sum_tests rankRequest b J L V L' V' (dom.ordinary_supply cutoff) checks⟩

#print axioms PoolPlan.unsigned_of_sum_test
#print axioms PoolPlan.unsigned_of_sum_tests
#print axioms rh_of_sum_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
