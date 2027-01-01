import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimaryPlans

/-! # Ordinary RH from two finite labelled tables

The initial right sample determines the pivots and the common reference.
The comparison uses a fresh mesh. It may also use a different label,
since the root ordering need not be preserved under refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryMovingTrace (Frame)
open TerminalLatticeSource (integers)

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan)

def reads (b Y : PTm 1) (Ω : Set (Fm PTm 1)) :=
  ∃ J, labelWitness a.left a.right (a.rows rankRequest b) a.polynomial
    (a.rank rankRequest b) Y J Ω

theorem frame_of_readings (b Y : PTm 1) (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (int : integers a.polynomial (succ a.degreeIndex) ∈ theory M z)
    (valid : TerminalEulerRank.test a.polynomial (succ a.degreeIndex) ∈ theory M z)
    (hs : le one a.support ∈ theory M z) (h : a.reads b Y (theory M z)) :
    frameWitness (a.input rankRequest b).field Y (theory M z) := by
  obtain ⟨J,label⟩ := h
  exact frame_of_label a.left a.right (a.rows rankRequest b) a.polynomial (a.rank rankRequest b)
    Y J gen hx (of_derivation .nil (Common.one_le_succ a.degreeIndex)) int valid
    (a.rank_fits b hx) (of_derivation .nil (a.rows_positive rankRequest b)) hs label

variable (b J μ i : PTm 1) (f : Frame) (u v : ColumnChoices)

def labelTests (M : PRAModel) (z : M.V) :=
  let p := a.signedSquares rankRequest b f u (a.rightPivots b J μ i f v) J
  a.primaryConditions b J μ i f u v M z ∧ p.reads b (a.rightFrame b J μ i f v) (theory M z)

theorem primary_of_label (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (h : a.labelTests b J μ i f u v M z) : a.primaryTests b J μ i f u v M z := by
  let p := a.signedSquares rankRequest b f u (a.rightPivots b J μ i f v) J
  refine ⟨h.1,?_⟩
  obtain ⟨_,int,valid,hs,_⟩ := h.1
  exact p.frame_of_readings b (a.rightFrame b J μ i f v) gen hx int valid hs h.2

#print axioms frame_of_readings
#print axioms primary_of_label

end PoolPlan

theorem rh_of_label_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (J μ i : PTm 1) (f : Frame) (u v : ColumnChoices),
          a.labelTests b J μ i f u v M z) : RHDerivable := by
  apply rh_of_primary_plans
  intro M z gen hx b hb cover
  obtain ⟨a,J,μ,i,f,u,v,h⟩ := plans M z gen hx b hb cover
  exact ⟨a,J,μ,i,f,u,v,a.primary_of_label b J μ i f u v gen hx h⟩

#print axioms rh_of_label_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
