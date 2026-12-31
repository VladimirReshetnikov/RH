import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingEdgePoints
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRepresentative

/-! # Translation tests on an edge of the ordinary class tuple

Use the successor point as target, the current point as source.
A prescribed endpoint supplies the last target. The assertions are
uniform in the tuple bound and sample precision. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 72000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex threeMarks)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (radix edgeSource edgeTarget)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame movingPoint)
open PrimeRemainderAdmissibleRanks (nearRank)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLiftTuple (count edge)

def classRadix (f : Frame) (b x : PTm 1) :=
  radix (rankComparison codeRows codeIndex) (f.tag (inst1 cutoffCoordinate x)) b x

def finalPoint (f : Frame) (x e : PTm 1) :=
  let W := inst1 cutoffCoordinate x
  movingPoint codeRows (inst1 rankRequest.movingInputs.twist x) W
    (f.size W (nearRank W)) (fstT e) (sndT e)

def edgeComparison (f : Frame) (b x e j a : PTm 1) (l h : PTm 2)
    (y s i v k q p : PTm 1) :=
  let R := rankComparison codeRows codeIndex
  let W := inst1 cutoffCoordinate x
  let u := edgeSource R (f.tag W) b x (var 0) a
  let w := edgeTarget R (f.tag W) b x (var 0) (nearRank W) e a
  queryComparison rankRequest rankRequest.tailOrder x codeRows codeRows l h
    (f.size W (succ j)) (f.size W j) (fstT w) (sndT w) (fstT u) (sndT u) y s i v k q p

variable {M : PRAModel} {z : M.V} {b x e j a t : PTm 1}

theorem dominatesAt.cutoff_40 (hi : dominatesAt M z x) :
    le (num 40) (inst1 cutoffCoordinate x) ∈ theory M z := by
  simpa only [inst1,queryBound,scalarAt,PTm.subst_num] using hi (num 40)

theorem dominatesAt.adjacent_entries (hi : dominatesAt M z x)
    (f : Frame) (l h : PTm 2) (y s i v k q p : PTm 1)
    (ht : lt t (count (classRadix f b x) (var 0) (nearRank (inst1 cutoffCoordinate x))) ∈ theory M z)
    (hj : lt j (nearRank (inst1 cutoffCoordinate x)) ∈ theory M z)
    (ha : (a ≐ edge (classRadix f b x) (var 0) t j) ∈ theory M z)
    (last : finalPoint f x e ∈ theory M z) :
    edgeComparison f b x e j a l h y s i v k q p ∈ theory M z := by
  have points := f.edge_points (d := rankRequest.movingInputs.twist) (c := rankMarks)
    (F := .rows threeMarks)
    (b := b) hi.cutoff_40 ht hj ha last
  exact hi.point_comparison l h y s i v k q p points.2 points.1

#print axioms dominatesAt.cutoff_40
#print axioms dominatesAt.adjacent_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
