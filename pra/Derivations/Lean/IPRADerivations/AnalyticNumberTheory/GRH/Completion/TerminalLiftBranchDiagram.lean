import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEdgeCoordinates

/-! # Dropping one dimension at the end of a lift

The mask acts on the slots in the final diagram. At full height
a box must be removed. In a shorter column the mask determines
whether its last box is removed. Both diagrams use the same slots. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingBranch (lower lower_gram positive_diagram embedding)
open GaussianFillingExtension (fits_diagram)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadCodedMatrixAlgebra (matId)
open SpreadOrthogonalProjector (gram)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalLiftCredit (incoming incoming_valid levelWidth)
open TerminalRateDiagramRows (edgeRank rowProgram blockWidth)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t mask : PTm 1)

def slots := fullCount s.leftModulus x * blockWidth s x t
def lastDiagram := incoming s x t (nearRank x)
def lowerDiagram := lower (lastDiagram s x t) mask (slots s x t)
def lowerWidth := retainedFillingCount (lowerDiagram s x t mask) (slots s x t)
def branchMap := embedding (lowerDiagram s x t mask) (lastDiagram s x t) (slots s x t)

theorem branch_gram :
    Γ ⊢[PRAAx] gram (branchMap s x t mask) (levelWidth s x t (nearRank x)) (lowerWidth s x t mask)
      ≐ matId (lowerWidth s x t mask) := by
  have hm : Γ ⊢[PRAAx] le one (nearRank x) := pw_one_le Common.one_le_two _
  have hr : Γ ⊢[PRAAx] le one (edgeRank s x t (nearRank x)) :=
    le_trans (Common.one_le_mul _ _ hm (le_add_left _ _)) (le_add_left _ _)
  exact lower_gram mask (incoming_valid s x t (nearRank x))
    (fits_diagram rowProgram _ _ _ (add_le_add₂ (le_refl _)
      (mul_le_mul_right _ (Common.monus_le_self _ _))))
    (positive_diagram rowProgram _ _ _ _ hr)

#print axioms branch_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
