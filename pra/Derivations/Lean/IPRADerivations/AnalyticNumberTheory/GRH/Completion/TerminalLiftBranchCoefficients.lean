import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchColumn

/-! # The terminal restriction on integral source generators

The unsigned map takes each coefficient column of the upper flag
polynomial to a column of integers. The observation-dependent
Gaussian factor acts only after this map. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingAction (labelled flagTable flagDegree labelled_count)
open GaussianFillingBlocks (groups tag tag_covers assigned)
open GaussianFillingBranch (restrictionMatrix restriction_integral subst_embedding)
open GaussianIntegerCells (integerRect subst_integerRect)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open private natural_point_embed from IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramDiagonal
open SpreadCodedMatrixAlgebra (matScale subst_matScale rightMap_scale_left)
open SpreadMatrixTrace (same subst_same)
open SpreadOrthogonalProjector (subst_adjoint)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalLiftCredit (levelWidth incoming_valid)
open TerminalRateDiagramRows (edgeRank blockWidth rowProgram)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def sourceLabels :=
  let M := fullCount s.leftModulus x
  let R := edgeRank s x t (nearRank x)
  labelled tag (lastDiagram s x t) (groups M R) (slots s x t) M (blockWidth s x t)

def unsignedRestriction :=
  let M := fullCount s.leftModulus x
  let R := pred (edgeRank s x t (nearRank x))
  restrictionMatrix tag (targetDiagram s x t) (lastDiagram s x t) (groups M R)
    (slots s x t) M (blockWidth s x t) (branchDenominator s x t)

theorem source_count :
    Γ ⊢[PRAAx] retainedFillingCount (sourceLabels s x t) (slots s x t) ≐
      levelWidth s x t (nearRank x) := labelled_count tag _ _ _ _ _

theorem source_integral (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let m := levelWidth s x t (nearRank x)
    let k := targetWidth s x t
    let L := sourceLabels s x t
    let d := slots s x t
    let W := succ (flagDegree L d)
    Γ ⊢[PRAAx] integerRect (rightMap (unsignedRestriction s x t) (flagTable L d) k m W) k W := by
  have seed := (branch_denominator s x t srcF srcG large).andE₂.andE₂
  dsimp only [clearedSeed,projectedSeed] at seed
  ipra_rw [← natural_point_embed (branchDenominator s x t),target_projection s x t] at seed using
    [subst_integerRect,subst_matScale,subst_rightMap]
  exact restriction_integral (target_valid s x t) (incoming_valid s x t (nearRank x))
    (target_branches s x t srcF srcG large) (target_room s x t srcF srcG large)
    (last_initial_columns s x t) (tag_covers _ _) (assigned lowerProgram _ _ _ _ _)
    (assigned rowProgram _ _ _ _ _) (le_refl _) seed

theorem restriction_eq_scale (I ε : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] restriction s x t I ε ≐ matScale (branchScalar s x t I ε)
      (unsignedRestriction s x t) (targetWidth s x t) (levelWidth s x t (nearRank x)) := by
  let k := targetWidth s x t
  let m := levelWidth s x t (nearRank x)
  change Γ ⊢[PRAAx] matScale _ (matScale _ (rightMap (targetProjection s x t)
    (SpreadOrthogonalProjector.adjoint (branchMap s x t (chosenMask s x t)) m k) k k m) k m) k m ≐ _
  unfold branchMap
  ipra_rw [← natural_point_embed (branchDenominator s x t),target_projection s x t,chosen_diagram s x t srcF srcG large]
    using [subst_matScale,subst_rightMap,subst_adjoint,subst_embedding]

theorem restriction_columns (I ε V N : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let m := levelWidth s x t (nearRank x)
    let k := targetWidth s x t
    Γ ⊢[PRAAx] same (rightMap (restriction s x t I ε) V k m N)
      (matScale (branchScalar s x t I ε) (rightMap (unsignedRestriction s x t) V k m N) k N) k N := by
  dsimp only
  ipra_rw [restriction_eq_scale s x t I ε srcF srcG large] using [subst_same,subst_rightMap]
  exact rightMap_scale_left _ _ _ _ _ _

#print axioms source_count
#print axioms source_integral
#print axioms restriction_eq_scale
#print axioms restriction_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
