import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMarkedBranch

/-! # Recovering source coordinates at the terminal step

A fixed column of the original projection has computable coordinates
in the paired source. In particular this holds on every grouped flag
vector, with no rank or invertibility condition on its inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFillingAction (paired_valid paired_fixed_image flagProjection vector byGroup orbit_fixed)
open GaussianFillingBlocks (tag tag_covers assigned)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadMatrixTrace (same subst_same flip)
open TerminalLiftCredit (levelWidth incoming_valid)
open TerminalRateDiagramRows (rowProgram blockWidth)
open TerminalReferenceGram (selectedCoordinates selected_reconstruction)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def readSource (Z L : PTm 1) :=
  selectedCoordinates (pairedSource s x t) (slots s x t) Z L

theorem readSource_fixed (Z L : PTm 1)
    (fixed : let m := levelWidth s x t (nearRank x)
      let P := flagProjection (sourceLabels s x t) (slots s x t)
      Γ ⊢[PRAAx] same (rightMap P Z m m L) Z m L) :
    Γ ⊢[PRAAx] sourceCoordinates s x t Z (readSource s x t Z L) L := by
  have hd := incoming_valid (Γ := Γ) s x t (nearRank x)
  have e := selected_reconstruction (D := pairedSource s x t) (X := Z) (k := L)
    (paired_valid tag _ _ hd) (source_search s x t) (by
      dsimp only
      ipra_rw [paired_source_count s x t] using [subst_same,subst_rightMap]
      exact paired_fixed_image hd (tag_covers _ _) (assigned rowProgram _ _ _ _ _) fixed)
  dsimp only at e
  ipra_rw [paired_source_count s x t] at e using [subst_same,subst_rightMap]
  exact flip e

def sourceVector (W : PTm 1) :=
  let d := slots s x t
  vector (lastDiagram s x t) (byGroup tag W d (blockWidth s x t)) d

theorem readSource_vector (W : PTm 1) :
    let V := sourceVector s x t W
    Γ ⊢[PRAAx] sourceCoordinates s x t V (readSource s x t V one) one :=
  readSource_fixed s x t _ _ (orbit_fixed W (incoming_valid s x t (nearRank x))
    (tag_covers _ _) (assigned rowProgram _ _ _ _ _))

#print axioms readSource_fixed
#print axioms readSource_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
