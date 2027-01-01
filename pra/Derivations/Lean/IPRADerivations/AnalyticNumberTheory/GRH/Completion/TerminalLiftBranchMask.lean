import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchInterlacing

/-! # The restriction mask at the final rank

Compute the desired shorter diagram from its rows. A column is
marked exactly when the corresponding target column is shorter.
The resulting mask realizes that diagram as a code equality. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingBlocks (diagram)
open GaussianFillingBranch (lower_eq maskOf)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalRateDiagramRows (edgeRank rowData blockWidth)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def targetDiagram :=
  let m := nearRank x
  let j := monus m one
  diagram lowerProgram (fullCount s.leftModulus x) (blockWidth s x t)
    (edgeRank s x t j) (pred (edgeRank s x t m)) (rowData s x t j)

def targetWidth := retainedFillingCount (targetDiagram s x t) (slots s x t)

def chosenMask := maskOf (lastDiagram s x t) (targetDiagram s x t) (slots s x t)

theorem last_room :
    let m := nearRank x
    Γ ⊢[PRAAx] lt (edgeRank s x t (monus m one)) (edgeRank s x t m) := by
  intro m
  have pos : Γ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have step : Γ ⊢[PRAAx] lt (monus m one) m := by ipra_le! with [eq_add_of_le pos]
  have gap : Γ ⊢[PRAAx] le one (num 5*auxiliaryRank x+one) := le_add_left _ _
  exact le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ (Order.mul_lt_mul_right gap step))

theorem chosen_diagram (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] lowerDiagram s x t (chosenMask s x t) ≐ targetDiagram s x t :=
  lower_eq (blockWidth s x t) (interlace_places s x t (monus (nearRank x) one) srcF srcG large)
    (last_room s x t)

theorem chosen_width (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] targetWidth s x t ≐ lowerWidth s x t (chosenMask s x t) := by
  unfold lowerWidth
  ipra_rw [chosen_diagram s x t srcF srcG large] using [subst_retainedFillingCount]

#print axioms last_room
#print axioms chosen_diagram
#print axioms chosen_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
