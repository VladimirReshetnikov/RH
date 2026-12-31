import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLookup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRankTuples
import IPRADerivations.Foundations.GeneratedModels.FirstCoverDigits

/-! # Decoding an ordinary point at the rank of a tuple digit

The relation reads a rank tag paired with the cutoff input. Undo
that pairing for the field and the dimension and use the tag for
the rank alone. No completeness of the class lists is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 64000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset
  (TransportLevel codeRows codeIndex pointAt matched_point point_at_rank)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches digit_spec digitRow radix)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrimeRemainderAdmissibleRanks (nearRank)
open TerminalLiftTuple (count)

variable {M : PRAModel} {z : M.V} {F : TransportLevel}
  {d X c U t x i j b p : PTm 1}

theorem rank_point_of_match
    (hit : Matches M z (movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c)
      (pairT t x) i i)
    (rank : (inst1 rankValue (pairT t x) ≐ U) ∈ theory M z) :
    movingPoint codeRows (inst1 d x) (inst1 X x) U (fstT i) (sndT i) ∈ theory M z := by
  unfold movingRelation at hit
  have u := matched_point hit
  unfold pointAt at u
  rw [inst1_E,inst1_a,inst1_C,inst1_dimension,rankInput_at,rankInput_at,
    ← inst1_E,← inst1_a,← inst1_C,← inst1_dimension] at u
  have e : (sndT (pairT t x) ≐ x) ∈ theory M z := by
    ipra_derive []
    exact snd_pair t x
  have v := point_at_rank u e rank
  rw [inst1_E,inst1_a,inst1_C,inst1_dimension] at v
  exact v

theorem Frame.digit_point (f : Frame)
    (hw : le (num 40) (inst1 X x) ∈ theory M z)
    (hp : let R := movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c
          let W := inst1 X x
          lt p (count (radix R (f.tag W) b x) (var 0) (nearRank W)) ∈ theory M z)
    (hj : lt j (nearRank (inst1 X x)) ∈ theory M z) :
    let R := movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c
    let W := inst1 X x
    let u := digitRow R (f.tag W) b x (var 0) p j
    movingPoint codeRows (inst1 d x) W (f.size W j) (fstT u) (sndT u) ∈ theory M z := by
  apply rank_point_of_match (digit_spec hp hj).2.1
  ipra_derive [hw,hj]
  exact (f.rank_at X x j hw (le_of_lt hj)).andE₂

#print axioms rank_point_of_match
#print axioms Frame.digit_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
