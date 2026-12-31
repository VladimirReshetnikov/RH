import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRightIndices
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankFibers

/-! # Equal multiplicities of the attained lift indices

Right multiplication carries any group label to any other and preserves
equality of lift indices when the class list is exhaustive. -/

set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 85000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (rankCount)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (count_uniform_right total_pos)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count)
open PrincipalSlots (width places groupSize unitRow liftBody)

variable {M : PRAModel} {z : M.V} {b x j i l : PTm 1}

theorem dominatesAt.group_size_pos (hi : dominatesAt M z x) :
    lt zero (groupSize x) ∈ theory M z := by
  ipra_derive [bd := hi.principal_parameters.1]
  exact total_pos (inst1 width x) (inst1 places x) bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁

theorem dominatesAt.lift_count_uniform (hi : dominatesAt M z x)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt l (groupSize x) ∈ theory M z) :
    let F := liftBody b x j b (unitRow x)
    let hits := fun a => count F (groupSize x) (var 0) (inst2 F a (var 0))
    (hits i ≐ hits l) ∈ theory M z := by
  have bd := hi.principal_parameters.1
  have p := ipra_fact [bd] => bd.andE₁.andE₁
  have q := ipra_fact [bd] => bd.andE₂.andE₁.andE₁
  exact count_uniform_right (d := inst1 width x) (f := inst1 places x)
    (F := liftBody b x j b (unitRow x)) (y := var 0) p q
    (fun _ _ _ u v w => hi.lift_equal_right complete hr u v w) g h

#print axioms dominatesAt.group_size_pos
#print axioms dominatesAt.lift_count_uniform

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
