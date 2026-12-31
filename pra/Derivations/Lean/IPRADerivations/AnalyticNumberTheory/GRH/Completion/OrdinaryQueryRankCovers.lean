import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRankData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryStageCovers

/-! # Exhaustive ordinary class lists for all ranks up to X⁷

The comparison uses the selected three primes and the two computed
norm generators. The only remaining hypothesis of the reduction is
the original class inequality, tested with access to the lists. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (threeMarks)
open LeanProofs.IPRA.Foundations.GeneratedModels (pull_bounds)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (FamilyBounds rankInput rankValue rankCount movingRelation)
open TerminalLiftLevel (rankLevelProgram selected_family)
open RHEndpointUnit (cutoff)

def rankRequest := (ordinary cutoff).actual cutoff cutoff

def rankMarks :=
  let s := rankRequest.movingInputs
  rankLevelProgram s cutoffCoordinate (movingOrder rankRequest.tailOrder) (fieldDiscriminant s)

def rankComparison (L V : PTm 2) :=
  movingRelation (.rows threeMarks) L V (rankInput rankRequest.movingInputs.twist)
    (rankInput cutoffCoordinate) rankValue rankMarks

theorem dominatesAt.rank_family {M : PRAModel} {z : M.V} {y : PTm 1} (hi : dominatesAt M z y) :
    FamilyBounds M z (.rows threeMarks) (rankInput rankRequest.movingInputs.twist)
      (rankInput cutoffCoordinate) rankValue rankMarks (inst1 (rankCount cutoffCoordinate) y) y := by
  have dom : dominates M (M.tm.eval y ![z]) := (pull_bounds M z y cutoffCoordinate queryBound).mp hi
  exact selected_family (M := M) (x := z) (s := rankRequest.movingInputs) (X := cutoffCoordinate)
    (t := movingOrder rankRequest.tailOrder) (J := fieldDiscriminant rankRequest.movingInputs)
    y dom.selected_rank_data

theorem ordinary_rank_bounds :
    stageBounds (.rows threeMarks) (rankInput rankRequest.movingInputs.twist)
      (rankInput cutoffCoordinate) rankValue rankMarks (rankCount cutoffCoordinate) :=
  fun _ _ _ _ hi => hi.rank_family

theorem eventual_unit_iff_rank_covers (L V : PTm 2) :
    (∃ k, eventualUnitClass k) ↔
      unitClassAtStages (rankComparison L V) (rankCount cutoffCoordinate) :=
  eventual_unit_iff_stages L V ordinary_rank_bounds

theorem rh_of_rank_covers (L V : PTm 2)
    (h : unitClassAtStages (rankComparison L V) (rankCount cutoffCoordinate)) : RHDerivable :=
  rh_of_unit_class_at_stages L V ordinary_rank_bounds h

#print axioms dominatesAt.rank_family
#print axioms ordinary_rank_bounds
#print axioms eventual_unit_iff_rank_covers
#print axioms rh_of_rank_covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
