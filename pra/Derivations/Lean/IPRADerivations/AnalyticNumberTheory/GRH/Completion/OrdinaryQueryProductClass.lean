import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRankLookup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProductPoint
import IPRADerivations.Foundations.GeneratedModels.FirstCoverAgreement

/-! # The finite class comparison respects multiplication

At the auxiliary tag, multiplying the two local matrices and reading
the representative of the product index give the same search result.
This holds at every cutoff. Exhaustiveness is needed to know that the
search returned a representative. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 86000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex twoPrimeRows pointCode)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Labels Matches code)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (rankCount moving_labels)
open PrincipalSlots (dimension groupSize groupRow productRow productIndex second)

variable {M : PRAModel} {z : M.V} {x i k t u v : PTm 1}

theorem dominatesAt.rank_code_congr (hi : dominatesAt M z x)
    (ht : lt t (inst1 (rankCount cutoffCoordinate) x) ∈ theory M z)
    (hit : Matches M z (rankComparison codeRows codeIndex) (pairT t x) u v) (b : PTm 1) :
    let idx := code (rankComparison codeRows codeIndex) b (pairT t x)
    (idx u ≐ idx v) ∈ theory M z := by
  obtain ⟨_,bounds⟩ := hi.rank_family t ht
  exact Labels.code_congr (moving_labels codeRows codeIndex bounds) hit b

theorem dominatesAt.group_product_match (hi : dominatesAt M z x)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) :
    let key := pointCode twoPrimeRows (inst1 second x)
    Matches M z (rankComparison codeRows codeIndex) (pairT (auxiliaryTag x) x)
      (key (groupRow x (productIndex x i k))) (key (productRow x i k)) := by
  obtain ⟨ht,r⟩ := mem_and_iff.mp hi.auxiliary_tag
  exact hi.rank_family.rank_match_of_accepts (L := twoPrimeRows) (γ := identityMat (dimension x))
    ht r (hi.group_point (hi.group_product g h)) (hi.product_point g h) (hi.group_rank_send g h)

theorem dominatesAt.group_product_class (hi : dominatesAt M z x)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) (b : PTm 1) :
    let idx := fun w => code (rankComparison codeRows codeIndex) b (pairT (auxiliaryTag x) x)
      (pointCode twoPrimeRows (inst1 second x) w)
    (idx (groupRow x (productIndex x i k)) ≐ idx (productRow x i k)) ∈ theory M z :=
  hi.rank_code_congr (mem_and_iff.mp hi.auxiliary_tag).1 (hi.group_product_match g h) b

#print axioms dominatesAt.rank_code_congr
#print axioms dominatesAt.group_product_match
#print axioms dominatesAt.group_product_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
