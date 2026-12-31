import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftTransport

/-! # The class of a translated observation depends on the product

Use the actual index of the last row and the two group labels. Pairing
their product with the identity gives a single representative with the
same matching candidates, hence the same lookup result at any cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 88000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches Labels code)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryMovingTrace (moving_labels)
open PrincipalSlots (degree groupSize groupRow productIndex unitRow liftTag
  extensionRank liftRows entry)

variable {M : PRAModel} {z : M.V} {x i k b j : PTm 1}

theorem dominatesAt.group_lift_match (hi : dominatesAt M z x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) :
    Matches M z (rankComparison codeRows codeIndex) (pairT (liftTag x) x)
      (entry b x j (groupRow x (productIndex x i k)) (unitRow x))
      (entry b x j (groupRow x i) (groupRow x k)) := by
  obtain ⟨ht,r⟩ := mem_and_iff.mp hi.lift_tag
  have l := hi.lift_point hr (hi.group_point (hi.group_product g h)) (unit_point M z x)
  have v := hi.lift_point hr (hi.group_point g) (hi.group_point h)
  have hit := hi.rank_family.rank_match_of_accepts (L := liftRows)
    (γ := identityMat (extensionRank x*degree x)) ht r l v (hi.group_lift_send hr g h)
  exact hit.of_eq (lift_code _ _ _ _ _) (lift_code _ _ _ _ _)

theorem dominatesAt.group_lift_matches_iff (hi : dominatesAt M z x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) (v : PTm 1) :
    let hit := Matches M z (rankComparison codeRows codeIndex) (pairT (liftTag x) x) v
    hit (entry b x j (groupRow x (productIndex x i k)) (unitRow x)) ↔
      hit (entry b x j (groupRow x i) (groupRow x k)) := by
  obtain ⟨_,bounds⟩ := hi.rank_family _ (mem_and_iff.mp hi.lift_tag).1
  exact Labels.matches_iff (moving_labels codeRows codeIndex bounds) (hi.group_lift_match hr g h) v

theorem dominatesAt.group_lift_class (hi : dominatesAt M z x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) (B : PTm 1) :
    let idx := code (rankComparison codeRows codeIndex) B (pairT (liftTag x) x)
    (idx (entry b x j (groupRow x (productIndex x i k)) (unitRow x)) ≐
      idx (entry b x j (groupRow x i) (groupRow x k))) ∈ theory M z :=
  hi.rank_code_congr (mem_and_iff.mp hi.lift_tag).1 (hi.group_lift_match hr g h) B

#print axioms dominatesAt.group_lift_match
#print axioms dominatesAt.group_lift_matches_iff
#print axioms dominatesAt.group_lift_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
