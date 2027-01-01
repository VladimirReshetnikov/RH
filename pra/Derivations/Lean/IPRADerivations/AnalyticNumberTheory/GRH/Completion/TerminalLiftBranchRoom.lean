import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchMask

/-! # Room for the final branching minor

At the last level the ambient rank has advanced while the column
heights still come from the preceding rank. The final row is therefore
free in every column. This holds for every mask before identifying
the chosen restriction with its prescribed target. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingAction (initialFilling)
open GaussianFillingBranch (room subst_room room_diagram initial_columns branches subst_branches
  positiveDimensions positive_diagram lower_valid lower_branches)
open GaussianFillingExtension (fits_diagram)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalFillingProductAction (fillingValid)
open TerminalRateDiagramRows (rowProgram rowData edgeRank blockWidth)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

theorem last_positive :
    Γ ⊢[PRAAx] positiveDimensions (lastDiagram s x t) (slots s x t) :=
  positive_diagram rowProgram (fullCount s.leftModulus x) (blockWidth s x t)
    (edgeRank s x t (monus (nearRank x) one)) (rowData s x t (monus (nearRank x) one))
    (le_trans (Common.one_le_succ _) (last_room s x t))

theorem branch_valid (mask : PTm 1) :
    Γ ⊢[PRAAx] fillingValid (lowerDiagram s x t mask) (slots s x t) :=
  lower_valid mask (fits_diagram rowProgram _ _ _ (le_of_lt (last_room s x t))) (last_positive s x t)

theorem branch_admissible (mask : PTm 1) :
    Γ ⊢[PRAAx] branches (lowerDiagram s x t mask) (lastDiagram s x t) (slots s x t) :=
  lower_branches mask (last_positive s x t)

theorem branch_room (mask : PTm 1) :
    Γ ⊢[PRAAx] room (lowerDiagram s x t mask) (lastDiagram s x t) (slots s x t) :=
  room_diagram rowProgram (fullCount s.leftModulus x) (blockWidth s x t)
    (rowData s x t (monus (nearRank x) one)) mask (last_room s x t)

theorem last_initial_columns :
    let D := lastDiagram s x t
    Γ ⊢[PRAAx] GaussianFillingAction.columns D (slots s x t) ≐ initialFilling D (slots s x t) :=
  initial_columns rowProgram (fullCount s.leftModulus x) (blockWidth s x t)
    (edgeRank s x t (monus (nearRank x) one)) (edgeRank s x t (nearRank x))
    (rowData s x t (monus (nearRank x) one))

theorem target_initial_columns :
    let D := targetDiagram s x t
    Γ ⊢[PRAAx] GaussianFillingAction.columns D (slots s x t) ≐ initialFilling D (slots s x t) :=
  initial_columns lowerProgram (fullCount s.leftModulus x) (blockWidth s x t)
    (edgeRank s x t (monus (nearRank x) one)) (pred (edgeRank s x t (nearRank x)))
    (rowData s x t (monus (nearRank x) one))

theorem target_branches (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] branches (targetDiagram s x t) (lastDiagram s x t) (slots s x t) := by
  ipra_rw [← chosen_diagram s x t srcF srcG large] using [subst_branches]
  exact branch_admissible s x t _

theorem target_room (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] room (targetDiagram s x t) (lastDiagram s x t) (slots s x t) := by
  ipra_rw [← chosen_diagram s x t srcF srcG large] using [subst_room]
  exact branch_room s x t _

#print axioms last_positive
#print axioms branch_valid
#print axioms branch_admissible
#print axioms branch_room
#print axioms last_initial_columns
#print axioms target_initial_columns
#print axioms target_branches
#print axioms target_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
