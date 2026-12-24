import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDampedSumBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEulerApproximation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalIntervalDifference
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSubtractGap

/-! # Comparing two subtractions from the same matrix entry

Write s for the original cell. One update removes weights of products,
the other removes products of weights. A common pair of mass bounds
controls both resulting cells and their absolute difference. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianEuclideanDistanceName (fraction)
open RationalAbsoluteProduct (transfer interval_difference)
open RationalArgmin (rationalLE rationalEq)
open RationalDivision (subtract)
open RationalFiniteSum (sum sum_interval)
open RationalGaussianEmbedding (scalarZero)
open RationalPermutationMatrix (comparison)

def reindexed (M : PRAModel) (x : M.V) (N m V q : PTm 1) (H W : PTm 2)
    (s c d : PTm 1) : Prop :=
  let y := (var 0 : PTm 1)
  ∃ F A B : PTm 2,
    (∀ i, lt i N ∈ theory M x →
      (rationalLE scalarZero (inst2 F i y) ⋏ rationalLE (inst2 F i y) (inst2 W i y)) ∈ theory M x) ∧
    rows M x m V q N A B H W ∧
    rationalEq s (sum F N y) ∈ theory M x ∧
    rationalEq c (subtract s (sum A N y)) ∈ theory M x ∧
    rationalEq d (subtract s (sum B N y)) ∈ theory M x

variable {M : PRAModel} {x : M.V} {N m V q K U s c d : PTm 1} {H W : PTm 2}

theorem reindexed.compare (data : reindexed M x N m V q H W s c d)
    (hm : le two m ∈ theory M x) (hq : le one q ∈ theory M x)
    (mass : rationalLE (sum H N (var 0)) (fraction U one) ∈ theory M x)
    (weight : rationalLE (sum W N (var 0)) (fraction K one) ∈ theory M x) :
    comparison c d K U (pw two V*q) ∈ theory M x := by
  obtain ⟨F,A,B,major,r,hs,hc,hd⟩ := data
  have hf := sum_interval weight major
  obtain ⟨ha,hb⟩ := r.bounds hq weight
  have err := r.error hm hq mass
  ipra_derive [hf,ha,hb,err,hs,hc,hd]
  have start := Prf.andI (RationalOrderLaws.rationalLE_of_rationalEq_right hs.eqSymm hf.andE₁)
    (RationalOrderLaws.rationalLE_of_rationalEq_left hs.eqSymm hf.andE₂)
  exact .andI (interval_difference start ha hc)
    (.andI (interval_difference start hb hd) (transfer hc hd err))

#print axioms reindexed.compare

end LeanProofs.IPRA.Analysis.BinaryDamping
