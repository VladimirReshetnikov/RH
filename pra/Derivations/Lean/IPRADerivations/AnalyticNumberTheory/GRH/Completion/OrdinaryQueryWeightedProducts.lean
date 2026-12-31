import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRightTranslation

/-! # Counting and weighting the classes reached from a fixed last row

Count over the varying projector label. The count of any given class
index is unchanged by the fixed right factor. For a general rational
weight, read the original label at the inverse image of the product.
Both statements hold independently of the class lookup cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalFiniteSum (sum)
open LeanProofs.IPRA.Analysis.RationalPermutationSum
  (atImage atIndex reindex_weights count_reindexed sum_eq)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (rightIndex)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrincipalSlots (groupSize groupRow rightData unitRow liftBody)

variable {M : PRAModel} {z : M.V} {b x j k l : PTm 1}

theorem dominatesAt.lift_index_count (hi : dominatesAt M z x)
    (hr : lt j (rowCount b x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z)
    (B c : PTm 1) :
    let hits := fun u => count (liftBody b x j B u) (groupSize x) (var 0) c
    (hits (unitRow x) ≐ hits (groupRow x k)) ∈ theory M z := by
  ipra_derive [p := hi.permutes_product h,r := hi.reindex_lift hr h B]
  exact count_reindexed c p r

theorem dominatesAt.lift_count_independent (hi : dominatesAt M z x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt l (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z)
    (B c : PTm 1) :
    let hits := fun i => count (liftBody b x j B (groupRow x i)) (groupSize x) (var 0) c
    (hits l ≐ hits k) ∈ theory M z := by
  ipra_derive [s := hi.lift_index_count hr g B c,t := hi.lift_index_count hr h B c]
  exact s.eqSymm.eqTrans t

theorem dominatesAt.lift_weighted_sum (hi : dominatesAt M z x)
    (hr : lt j (rowCount b x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z)
    (B : PTm 1) (W : PTm 3) (a : PTm 1) :
    let atProduct := atImage W (rightIndex true) (liftBody b x j B (unitRow x))
    let original := atIndex W (liftBody b x j B (groupRow x k))
    (sum original (groupSize x) (pairT (var 0) a) ≐
      sum atProduct (groupSize x) (pairT (rightData x k) (pairT (var 0) a))) ∈ theory M z := by
  ipra_derive [p := hi.permutes_product h,r := hi.reindex_lift hr h B]
  exact (sum_eq p (reindex_weights W a p r)).eqSymm

#print axioms dominatesAt.lift_index_count
#print axioms dominatesAt.lift_count_independent
#print axioms dominatesAt.lift_weighted_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
