import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLastBorder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRankEntries

/-! # Ordinary class representatives up to and including the final rank

The last row class is selected separately from the tuple of lift
classes. Its index can range over the whole last list, even though
the last digit of the lift tuple is padding. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 64000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (TransportLevel codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (representative representative_spec radix)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrimeRemainderAdmissibleRanks (nearRank)
open TerminalLiftKernel.Program (classes)

variable {M : PRAModel} {z : M.V} {F : TransportLevel} {d X c x b i j : PTm 1}

theorem FamilyBounds.frame_radix_of_occupied
    (h : FamilyBounds M z F d (rankInput X) rankValue c (inst1 (rankCount X) x) x)
    (occupied : FirstCover.Occupied M z
      (movingRelation F codeRows codeIndex d (rankInput X) rankValue c) (inst1 (rankCount X) x) b x)
    (f : Frame) (hw : le (num 40) (inst1 X x) ∈ theory M z)
    (hj : le j (nearRank (inst1 X x)) ∈ theory M z) :
    let R := movingRelation F codeRows codeIndex d (rankInput X) rankValue c
    let W := inst1 X x
    let r := inst2 (radix R (f.tag W) b x) j (var 0)
    le one r ∈ theory M z ∧ le r (classes W) ∈ theory M z := by
  intro R W r
  unfold r
  rw [FirstCover.radix_at]
  apply h.class_size_of_occupied occupied
  ipra_derive [hw,hj]
  exact (f.rank_at X x j hw hj).andE₁

theorem FamilyBounds.frame_radix
    (h : FamilyBounds M z F d (rankInput X) rankValue c (inst1 (rankCount X) x) x)
    (complete : FirstCover.Simultaneous M z
      (movingRelation F codeRows codeIndex d (rankInput X) rankValue c) (inst1 (rankCount X) x) b x)
    (f : Frame) (hw : le (num 40) (inst1 X x) ∈ theory M z)
    (hj : le j (nearRank (inst1 X x)) ∈ theory M z) :
    let R := movingRelation F codeRows codeIndex d (rankInput X) rankValue c
    let W := inst1 X x
    let r := inst2 (radix R (f.tag W) b x) j (var 0)
    le one r ∈ theory M z ∧ le r (classes W) ∈ theory M z :=
  h.frame_radix_of_occupied (h.occupied_of_complete complete) f hw hj

theorem Frame.representative_point (f : Frame)
    (hw : le (num 40) (inst1 X x) ∈ theory M z)
    (hj : le j (nearRank (inst1 X x)) ∈ theory M z)
    (hi : let R := movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c
          lt i (inst2 (radix R (f.tag (inst1 X x)) b x) j (var 0)) ∈ theory M z) :
    let R := movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c
    let W := inst1 X x
    let u := inst2 (representative R (f.tag W) b x) (pairT j i) (var 0)
    movingPoint codeRows (inst1 d x) W (f.size W j) (fstT u) (sndT u) ∈ theory M z := by
  have hit := (representative_spec hi).2.1
  rw [inst1_var] at hit
  apply rank_point_of_match hit
  ipra_derive [hw,hj]
  exact (f.rank_at X x j hw hj).andE₂

#print axioms FamilyBounds.frame_radix_of_occupied
#print axioms FamilyBounds.frame_radix
#print axioms Frame.representative_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
