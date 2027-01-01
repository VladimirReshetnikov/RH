import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRightFibers
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections

/-! # Range and representative of a computed lift index

Every lookup at a complete cutoff reads a representative of the
actual point from the final lift list, including when the supplied
point code exceeds that cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex twoPrimeRows)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInto)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff of_derivation boundedInto_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches Simultaneous representative
  radix_at representative_at)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame moving_lookup moving_point_at_tag rankCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrincipalSlots (unitRow second groupRow groupSize liftBody liftBody_point liftTag entry)

def liftCount (b x : PTm 1) :=
  inst2 (classRadix .lift b x) (nearRank (inst1 cutoffCoordinate x)) (var 0)

def liftRepresentative (b x i : PTm 1) :=
  let W := inst1 cutoffCoordinate x
  inst2 (representative (rankComparison codeRows codeIndex) (Frame.lift.tag W) b x)
    (pairT (nearRank W) i) (var 0)

variable {M : PRAModel} {z : M.V} {b x j i w : PTm 1}

theorem dominatesAt.lift_body_lookup (hi : dominatesAt M z x)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z)
    (aux : auxiliaryPoint twoPrimeRows x (inst1 second x) w ∈ theory M z) :
    let a := inst2 (liftBody b x j b w) i (var 0)
    lt a (liftCount b x) ∈ theory M z ∧
      Matches M z (rankComparison codeRows codeIndex) (pairT (liftTag x) x)
        (liftRepresentative b x a) (entry b x j (groupRow x i) w) := by
  obtain ⟨ht,r⟩ := mem_and_iff.mp hi.lift_tag
  obtain ⟨_,labels⟩ := hi.rank_family _ ht
  have v := hi.lift_point hr (hi.group_point g) aux
  obtain ⟨ltA,hit⟩ := moving_lookup labels (complete _ ht) (moving_point_at_tag r v)
  dsimp only [liftCount,classRadix,liftRepresentative]
  rw [liftBody_point,radix_at]
  exact ⟨ltA,hit.of_eq (of_derivation .nil (representative_at _ _ _ _ _ _)) (lift_code _ _ _ _ _)⟩

theorem dominatesAt.lift_range (hi : dominatesAt M z x)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (aux : auxiliaryPoint twoPrimeRows x (inst1 second x) w ∈ theory M z) :
    boundedInto (liftBody b x j b w) (groupSize x) (liftCount b x) (var 0) ∈ theory M z :=
  boundedInto_iff.mpr fun _ g => (hi.lift_body_lookup complete hr g aux).1

theorem LiftCovered.index_lt (cover : LiftCovered M z b x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) :
    lt (inst2 (liftBody b x j b (unitRow x)) i (var 0)) (liftCount b x) ∈ theory M z := by
  dsimp only [liftCount,classRadix]
  rw [liftBody_point,radix_at]
  exact (cover j hr i g).1

theorem LiftCovered.range (cover : LiftCovered M z b x)
    (hr : lt j (rowCount b x) ∈ theory M z) :
    boundedInto (liftBody b x j b (unitRow x)) (groupSize x) (liftCount b x) (var 0) ∈ theory M z :=
  boundedInto_iff.mpr fun _ g => cover.index_lt hr g

#print axioms LiftCovered.index_lt
#print axioms LiftCovered.range
#print axioms dominatesAt.lift_body_lookup
#print axioms dominatesAt.lift_range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
