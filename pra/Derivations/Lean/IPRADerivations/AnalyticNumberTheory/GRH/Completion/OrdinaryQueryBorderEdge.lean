import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRowEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAdjacentEntries

/-! # Bordering a translated member of the last row list

The outer row index is independent of the tuple. Exhaustiveness gives
the range of the outer sum. To validate a particular endpoint, only
membership of the index in the range and the translation are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 74000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex threeMarks)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous representative)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame lastBorder last_border_point movingPoint rankCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open TerminalLiftKernel.Program (classes)
open TerminalNullChoice.Stage (rowRank)

def rowCount (b x : PTm 1) :=
  inst2 (classRadix .row b x) (nearRank (inst1 cutoffCoordinate x)) (var 0)

def lastRow (b x i : PTm 1) :=
  let W := inst1 cutoffCoordinate x
  inst2 (representative (rankComparison codeRows codeIndex) (Frame.row.tag W) b x)
    (pairT (nearRank W) i) (var 0)

def borderEntry (G : PTm 2) (b x i B u : PTm 1) :=
  let v := lastRow b x i
  lastBorder codeRows G (inst1 cutoffCoordinate x) (fstT v) B (sndT v) u

variable {M : PRAModel} {z : M.V} {G : PTm 2} {b x i B u : PTm 1}

theorem dominatesAt.row_count_of_occupied (hx : dominatesAt M z x) (gen : Generated M z)
    (occupied : LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover.Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x) :
    le one (rowCount b x) ∈ theory M z ∧
      le (rowCount b x) (classes (inst1 cutoffCoordinate x)) ∈ theory M z :=
  (ordinary_rank_bounds M z gen x hx).frame_radix_of_occupied occupied .row hx.cutoff_40
    (of_derivation .nil (le_refl (nearRank (inst1 cutoffCoordinate x))))

theorem dominatesAt.row_count (hi : dominatesAt M z x) (gen : Generated M z)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x) :
    le one (rowCount b x) ∈ theory M z ∧
      le (rowCount b x) (classes (inst1 cutoffCoordinate x)) ∈ theory M z :=
  hi.row_count_of_occupied gen (hi.rank_family.occupied_of_complete complete)

theorem dominatesAt.last_row (hi : dominatesAt M z x)
    (hr : lt i (rowCount b x) ∈ theory M z) :
    finalPoint .row x (lastRow b x i) ∈ theory M z :=
  Frame.row.representative_point (d := rankRequest.movingInputs.twist) (c := rankMarks)
    (F := .rows threeMarks) (b := b) hi.cutoff_40
    (of_derivation .nil (le_refl (nearRank (inst1 cutoffCoordinate x)))) hr

theorem rank_twist_at (x : PTm 1) :
    ([] : List (Fm PTm 1)) ⊢[PRAAx] rem (inst1 rankRequest.movingInputs.twist x)
      (num 18480) ≐ num 9239 := by
  simpa only [inst1,List.map_nil,Fm.subst_eq,rem,subst_ap2,PTm.subst_num] using
    (query_twist_residue rankRequest (le_add_left _ _)).subst ![x]

theorem dominatesAt.border_entry (hi : dominatesAt M z x)
    (hr : lt i (rowCount b x) ∈ theory M z)
    (g : let W := inst1 cutoffCoordinate x
         movingPoint G (inst1 rankRequest.movingInputs.twist x) W (rowRank W (nearRank W)) B u ∈
           theory M z) :
    finalPoint .lift x (borderEntry G b x i B u) ∈ theory M z := by
  have r := hi.last_row hr
  unfold finalPoint Frame.size at r
  ipra_derive [hw := hi.cutoff_40,r,g]
  exact last_border_point hw ((rank_twist_at x).weaken (List.nil_subset _)) r g

#print axioms dominatesAt.row_count_of_occupied
#print axioms dominatesAt.row_count
#print axioms dominatesAt.last_row
#print axioms rank_twist_at
#print axioms dominatesAt.border_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
