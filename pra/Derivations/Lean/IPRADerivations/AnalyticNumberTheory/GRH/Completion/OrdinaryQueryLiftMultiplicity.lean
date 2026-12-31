import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftRange
import IPRADerivations.Combinatorics.FiniteQuotients.UniformImageSize

/-! # Counting the distinct lifts of one last row

Use the multiplicity of the index at group rank zero. A label outside
the image contributes zero. Every label in the image contributes that
same multiplicity, for any fixed second group factor. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Combinatorics.UniformFiberCardinality
  (imageSize size_of_uniform_image count_of_uniform_image)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (rankCount)
open PrincipalSlots (groupSize groupRow unitRow liftBody)

def liftMultiplicity (b x j : PTm 1) :=
  let F := liftBody b x j b (unitRow x)
  count F (groupSize x) (var 0) (inst2 F zero (var 0))

def liftImageSize (b x j : PTm 1) :=
  imageSize (liftBody b x j b (unitRow x)) (groupSize x) (liftCount b x) (var 0)

variable {M : PRAModel} {z : M.V} {b x j k : PTm 1}

theorem dominatesAt.lift_image_size (hi : dominatesAt M z x)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (hr : lt j (rowCount b x) ∈ theory M z) :
    (groupSize x ≐ liftMultiplicity b x j * liftImageSize b x j) ∈ theory M z :=
  size_of_uniform_image (hi.lift_range complete hr (unit_point M z x))
    (fun _ h => hi.lift_count_uniform complete hr h hi.group_size_pos)

theorem dominatesAt.lift_sizes_positive (hi : dominatesAt M z x)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (hr : lt j (rowCount b x) ∈ theory M z) :
    (le one (liftMultiplicity b x j) ⋏ le one (liftImageSize b x j)) ∈ theory M z := by
  ipra_derive [p := hi.group_size_pos,e := hi.lift_image_size complete hr]
  have pos := lt_congr (.eqRefl zero) e p
  exact .andI (OrderTactics.one_le_of_mul_left pos) (OrderTactics.one_le_of_mul_right pos)

theorem dominatesAt.lift_hits (hi : dominatesAt M z x)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (h : lt k (groupSize x) ∈ theory M z) (c : PTm 1) :
    let hits := fun w => count (liftBody b x j b w) (groupSize x) (var 0) c
    (hits (groupRow x k) ≐ liftMultiplicity b x j * Signum.sg (hits (unitRow x))) ∈ theory M z := by
  have v := count_of_uniform_image (F := liftBody b x j b (unitRow x))
    (N := groupSize x) (h := liftMultiplicity b x j) (y := var 0)
    (fun _ g => hi.lift_count_uniform complete hr g hi.group_size_pos) c
  ipra_derive [v,e := hi.lift_index_count hr h b c]
  exact e.eqSymm.eqTrans v

#print axioms dominatesAt.lift_image_size
#print axioms dominatesAt.lift_sizes_positive
#print axioms dominatesAt.lift_hits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
