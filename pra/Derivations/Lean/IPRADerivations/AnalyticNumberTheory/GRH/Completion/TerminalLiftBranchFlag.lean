import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagCommute
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchCompression

/-! # Equivariance of the projection used by the restriction

The target has one matrix of size one less than the last ambient
rank at each place. Its column heights fit by the last rank gap.
Thus the concrete projection fixes all flag vectors and commutes
with the product action, even for singular input matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 60000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingAction (operator vector flagProjection byGroup labelled_count orbit_fixed flag_commute)
open GaussianFillingBlocks (tag tag_covers assigned valid groups)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadMatrixTrace (same subst_same)
open SpreadProjectorSize (onto subst_onto)
open TerminalFillingProductAction (fillingValid)
open TerminalRateDiagramRows (edgeRank rowData blockWidth)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def targetProjection := onto (generators s x t) (targetWidth s x t) (generatorCount s x t)

def repeatAtPlaces (A : PTm 1) := byGroup tag A (slots s x t) (blockWidth s x t)

theorem target_valid :
    Γ ⊢[PRAAx] fillingValid (targetDiagram s x t) (slots s x t) :=
  valid lowerProgram _ _ _ (Common.le_pred_of_lt (last_room s x t))

theorem target_projection :
    Γ ⊢[PRAAx] targetProjection s x t ≐ flagProjection (targetLabels s x t) (slots s x t) := by
  unfold targetProjection flagProjection targetLabels
  let M := fullCount s.leftModulus x
  let R := pred (edgeRank s x t (nearRank x))
  have e := labelled_count (Γ := Γ) tag (targetDiagram s x t) (groups M R)
    (slots s x t) M (blockWidth s x t)
  ipra_rw [e] using [subst_onto]

theorem target_orbit (A : PTm 1) :
    let r := targetWidth s x t
    let V := vector (targetDiagram s x t) (repeatAtPlaces s x t A) (slots s x t)
    Γ ⊢[PRAAx] same (rightMap (targetProjection s x t) V r r one) V r one := by
  intro r V
  ipra_rw [target_projection s x t] using [subst_same,subst_rightMap]
  exact orbit_fixed A (target_valid s x t) (tag_covers _ _) (assigned lowerProgram _ _ _ _ _)

theorem target_commute (A : PTm 1) :
    let r := targetWidth s x t
    let U := operator (targetDiagram s x t) (repeatAtPlaces s x t A) (slots s x t)
    let P := targetProjection s x t
    Γ ⊢[PRAAx] rightMap P U r r r ≐ rightMap U P r r r := by
  intro r U P
  unfold P
  ipra_rw [target_projection s x t] using [subst_rightMap]
  exact flag_commute A (target_valid s x t) (tag_covers _ _) (assigned lowerProgram _ _ _ _ _)

#print axioms target_valid
#print axioms target_projection
#print axioms target_orbit
#print axioms target_commute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
