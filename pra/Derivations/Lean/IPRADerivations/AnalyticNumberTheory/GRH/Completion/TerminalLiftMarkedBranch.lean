import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPairedTransfer
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRestrictionImage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionMarkedMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPairedBranch

/-! # The terminal restriction in computed marked bases

The paired source search supplies the integral expansion of its
basis in flag coefficients. In the paired target the search gives
an exact expansion of every column fixed by its flag projection.
The signed observation acts through a single scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFillingAction (paired_valid paired_integer_image paired_fixed_image)
open GaussianFillingBlocks (tag tag_covers assigned)
open GaussianFillingBranch (restriction_fixed)
open GaussianIntegerCells (integerRect subst_integerRect)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadCodedMatrixAlgebra (matScale matScale_congr)
open SpreadMatrixTrace (same subst_same chain flip)
open TerminalLiftCredit (levelWidth incoming_valid)
open TerminalRateDiagramRows (rowProgram)
open TerminalReferenceGram (count selectedColumns selectedMap selectedMap_integer selectedMap_exact)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def integralBranch :=
  selectedMap (unsignedRestriction s x t) (pairedTarget s x t) (pairedSource s x t) (slots s x t)

theorem integralBranch_integer (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let d := slots s x t
    Γ ⊢[PRAAx] integerRect (integralBranch s x t)
      (count (pairedTarget s x t) d) (count (pairedSource s x t) d) := by
  refine selectedMap_integer (unsignedRestriction s x t) (pairedTarget s x t) (source_search s x t) ?_
  dsimp only
  ipra_rw [paired_target_count s x t,paired_source_count s x t] using [subst_integerRect,subst_rightMap]
  exact paired_integer_image (incoming_valid s x t (nearRank x)) (tag_covers _ _)
    (assigned rowProgram _ _ _ _ _) (source_integral s x t srcF srcG large)

theorem integralBranch_exact (I ε : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let d := slots s x t
    let m := levelWidth s x t (nearRank x)
    let k := targetWidth s x t
    let N := count (pairedSource s x t) d
    let K := count (pairedTarget s x t) d
    let X := selectedColumns (pairedSource s x t) d
    let Y := selectedColumns (pairedTarget s x t) d
    Γ ⊢[PRAAx] same (rightMap (restriction s x t I ε) X k m N)
      (matScale (branchScalar s x t I ε) (rightMap Y (integralBranch s x t) k K N) k N) k N := by
  have recon := selectedMap_exact (Γ := Γ) (A := pairedTarget s x t) (unsignedRestriction s x t)
    (pairedSource s x t) (paired_valid tag _ _ (target_valid s x t)) (target_search s x t) (by
      dsimp only
      ipra_rw [paired_target_count s x t,paired_source_count s x t] using [subst_same,subst_rightMap]
      exact paired_fixed_image (target_valid s x t) (tag_covers _ _) (assigned lowerProgram _ _ _ _ _)
        (restriction_fixed tag _ _ _ _ _ _ _ _ _))
  dsimp only at recon
  ipra_rw [paired_target_count s x t,paired_source_count s x t] at recon using [subst_same,subst_rightMap]
  exact chain (restriction_columns s x t I ε _ _ srcF srcG large)
    (matScale_congr (.eqRefl _) (flip recon))

#print axioms integralBranch_integer
#print axioms integralBranch_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
