import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftMultiplicity
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankOrbit

/-! # Two last rows with a common lift index

If the rows meet at one pair of inputs, move those inputs together
through the group. Both lists are then permutations of the same list.
Their multiplicities and the sizes of their images agree. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 85000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Combinatorics.UniformFiberCardinality (frequencies)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (orbit_counts_eq)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (rankCount)
open PrincipalSlots (width places groupSize groupRow unitRow liftBody)

variable {M : PRAModel} {z : M.V} {b x j r i l : PTm 1}
  (hi : dominatesAt M z x)
  (complete : Simultaneous M z (rankComparison codeRows codeIndex)
    (inst1 (rankCount cutoffCoordinate) x) b x)
  (hj : lt j (rowCount b x) ∈ theory M z) (hr : lt r (rowCount b x) ∈ theory M z)
  (g : lt i (groupSize x) ∈ theory M z) (h : lt l (groupSize x) ∈ theory M z)
  (hit : (inst2 (liftBody b x j b (unitRow x)) i (var 0) ≐
    inst2 (liftBody b x r b (unitRow x)) l (var 0)) ∈ theory M z)

include hi complete hj hr g h hit

theorem dominatesAt.lift_orbit_counts (c : PTm 1) :
    let hits := fun s => count (liftBody b x s b (unitRow x)) (groupSize x) (var 0) c
    (hits j ≐ hits r) ∈ theory M z := by
  have bd := hi.principal_parameters.1
  have p := ipra_fact [bd] => bd.andE₁.andE₁
  have q := ipra_fact [bd] => bd.andE₂.andE₁.andE₁
  exact orbit_counts_eq (d := inst1 width x) (f := inst1 places x) p q
    (fun _ _ _ u v w => hi.lift_equal_across complete hj hr u v w) g h hit c

theorem dominatesAt.lift_orbit_hits {a d : PTm 1}
    (ha : lt a (groupSize x) ∈ theory M z) (hd : lt d (groupSize x) ∈ theory M z) (c : PTm 1) :
    let hits := fun s t => count (liftBody b x s b (groupRow x t)) (groupSize x) (var 0) c
    (hits j a ≐ hits r d) ∈ theory M z := by
  ipra_derive [u := hi.lift_index_count hj ha b c,v := hi.lift_index_count hr hd b c,
    e := hi.lift_orbit_counts complete hj hr g h hit c]
  exact u.eqSymm.eqTrans (e.eqTrans v)

theorem dominatesAt.lift_orbit_sizes :
    (liftMultiplicity b x j ≐ liftMultiplicity b x r ⋏
      liftImageSize b x j ≐ liftImageSize b x r) ∈ theory M z := by
  let F := liftBody b x j b (unitRow x)
  let G := liftBody b x r b (unitRow x)
  have e := hi.lift_orbit_counts complete hj hr g h hit (inst2 F i (var 0))
  have m : (liftMultiplicity b x j ≐ liftMultiplicity b x r) ∈ theory M z := by
    ipra_derive [hit,e,u := hi.lift_count_uniform complete hj hi.group_size_pos g,
      v := hi.lift_count_uniform complete hr h hi.group_size_pos]
    have change := congrInst2 (frequencies G) hit (.eqRefl (pairT (groupSize x) (var 0)))
    exact u.eqTrans (e.eqTrans (change.eqTrans v))
  ipra_derive [m,p := hi.lift_sizes_positive complete hj,u := hi.lift_image_size complete hj,
    v := hi.lift_image_size complete hr]
  exact .andI m (Common.mul_cancel_eq (Common.pos_of_one_le p.andE₁)
    (u.eqSymm.eqTrans (v.eqTrans (congrMul m.eqSymm (.eqRefl _)))))

#print axioms dominatesAt.lift_orbit_counts
#print axioms dominatesAt.lift_orbit_hits
#print axioms dominatesAt.lift_orbit_sizes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
