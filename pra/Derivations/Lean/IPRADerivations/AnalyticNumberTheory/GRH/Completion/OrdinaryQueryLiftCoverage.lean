import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftBody
import IPRADerivations.Foundations.GeneratedModels.FirstCoverWindow

/-! # Representatives for the queries used by the ordinary lift

It suffices to cover the identity in the second slot, at every retained
row and every group index. The two rows in a comparison may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 80000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (pointCode codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous code Matches)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (moving_active moving_point_at_tag rankCount)
open PrincipalSlots (liftTag liftRows liftCutoff liftArgs groupSize groupRow unitRow)

def PrincipalSlots.liftTarget (b x j i : PTm 1) :=
  pointCode liftRows (liftCutoff b x j) (liftArgs b x j (groupRow x i) (unitRow x))

open PrincipalSlots (liftTarget)

def LiftCovered (M : PRAModel) (z : M.V) (b x : PTm 1) :=
  ∀ j, lt j (rowCount b x) ∈ theory M z → ∀ i, lt i (groupSize x) ∈ theory M z →
    let R := rankComparison codeRows codeIndex
    let y := pairT (liftTag x) x
    let t := liftTarget b x j i
    let k := code R b y t
    lt k (FirstCover.length R b y) ∈ theory M z ∧ Matches M z R y (FirstCover.entry R b y k) t

variable {M : PRAModel} {z : M.V} {b x j i r l : PTm 1}

theorem dominatesAt.lift_covered (hi : dominatesAt M z x)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x) :
    LiftCovered M z b x := by
  intro j hj i g
  obtain ⟨ht,rank⟩ := mem_and_iff.mp hi.lift_tag
  have v := hi.lift_point hj (hi.group_point g) (unit_point M z x)
  exact (hi.rank_family.labels codeRows codeIndex).lookup complete ht
    (moving_active (moving_point_at_tag rank v))

theorem dominatesAt.lift_match_iff (hi : dominatesAt M z x) (cover : LiftCovered M z b x)
    (hj : lt j (rowCount b x) ∈ theory M z) (hr : lt r (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt l (groupSize x) ∈ theory M z) :
    let R := rankComparison codeRows codeIndex
    let y := pairT (liftTag x) x
    let u := liftTarget b x j i
    let v := liftTarget b x r l
    Matches M z R y u v ↔ (code R b y u ≐ code R b y v) ∈ theory M z := by
  obtain ⟨ht,rank⟩ := mem_and_iff.mp hi.lift_tag
  have v := hi.lift_point hj (hi.group_point g) (unit_point M z x)
  exact (hi.rank_family.labels codeRows codeIndex).code_iff_of_lookups ht
    (moving_active (moving_point_at_tag rank v)) (cover j hj i g) (cover r hr l h).2

#print axioms dominatesAt.lift_covered
#print axioms dominatesAt.lift_match_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
