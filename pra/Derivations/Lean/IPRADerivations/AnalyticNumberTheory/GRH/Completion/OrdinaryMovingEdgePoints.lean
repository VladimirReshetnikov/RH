import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRankEntries
import IPRADerivations.Foundations.GeneratedModels.FirstCoverEdges

/-! # Two isometric points for every edge of a lift

The endpoint can be any supplied point of the last rank. Before
the last step both points are read from the same class tuple. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset
  (TransportLevel codeRows codeIndex isometric_point_congr)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
  (edgeSource edgeTarget edge_source edge_target_inside edge_target_last radix)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrimeRemainderAdmissibleRanks (nearRank)
open TerminalLiftTuple (count edge)
open TerminalNullChoice.Stage (subst_liftRank subst_rowRank)

theorem Frame.size_congr {n : ℕ} {Γ : List (Fm PTm n)} {i j : PTm n}
    (f : Frame) (W : PTm n) (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] f.size W i ≐ f.size W j := by
  cases f <;> dsimp only [size] <;> ipra_rw [h] using [subst_liftRank,subst_rowRank]

variable {M : PRAModel} {z : M.V} {F : TransportLevel}
  {d X c x j b p a e : PTm 1}

theorem Frame.edge_points (f : Frame)
    (hw : le (num 40) (inst1 X x) ∈ theory M z)
    (hp : let R := movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c
          let W := inst1 X x
          lt p (count (radix R (f.tag W) b x) (var 0) (nearRank W)) ∈ theory M z)
    (hj : lt j (nearRank (inst1 X x)) ∈ theory M z)
    (ha : let R := movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c
          (a ≐ edge (radix R (f.tag (inst1 X x)) b x) (var 0) p j) ∈ theory M z)
    (last : let W := inst1 X x
            movingPoint codeRows (inst1 d x) W (f.size W (nearRank W)) (fstT e) (sndT e) ∈
              theory M z) :
    let R := movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c
    let W := inst1 X x
    let l := edgeSource R (f.tag W) b x (var 0) a
    let h := edgeTarget R (f.tag W) b x (var 0) (nearRank W) e a
    movingPoint codeRows (inst1 d x) W (f.size W j) (fstT l) (sndT l) ∈ theory M z ∧
      movingPoint codeRows (inst1 d x) W (f.size W (succ j)) (fstT h) (sndT h) ∈ theory M z := by
  intro R W l h
  constructor
  · have r := f.digit_point hw hp hj
    ipra_derive [ha,r]
    exact isometric_point_congr (edge_source ha) (.eqRefl _) r
  · rcases mem_or_iff.mp (ipra_fact [hj] => lt_or_eq_of_le hj) with inside | endpoint
    · have r := f.digit_point hw hp inside
      ipra_derive [ha,inside,r]
      exact isometric_point_congr (edge_target_inside e ha inside) (.eqRefl _) r
    · ipra_derive [ha,endpoint,last]
      exact isometric_point_congr (edge_target_last e ha endpoint) (f.size_congr W endpoint) last

#print axioms Frame.size_congr
#print axioms Frame.edge_points

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
