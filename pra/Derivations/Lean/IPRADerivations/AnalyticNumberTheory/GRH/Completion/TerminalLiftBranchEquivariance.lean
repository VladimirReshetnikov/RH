import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchEquivariance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchCoefficients

/-! # The terminal restriction on block diagonal inputs

The scalar attached to the observation multiplies both sides.
Only the last diagonal entries at slots with an added box contribute
to the relative scalar between the two actions. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingAction (byGroup operator)
open GaussianFillingBlocks (groups tag tag_covers assigned)
open GaussianFillingBranch (blockWeight finalBlocks restriction_equivariant)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadCodedMatrixAlgebra (matScale)
open TerminalLiftCredit (incoming_valid levelWidth)
open TerminalRateDiagramRows (edgeRank blockWidth)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1) {F W S : PTm 1}

theorem restriction_block (I ε : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (h : let M := fullCount s.leftModulus x
      let r := pred (edgeRank s x t (nearRank x))
      Γ ⊢[PRAAx] finalBlocks (groups M r) F W S M) :
    let d := slots s x t
    let y := blockWidth s x t
    let m := levelWidth s x t (nearRank x)
    let k := targetWidth s x t
    let R := restriction s x t I ε
    let χ := blockWeight (targetDiagram s x t) (lastDiagram s x t) (byGroup tag S d y) d
    let X := operator (lastDiagram s x t) (byGroup tag F d y) d
    let Y := operator (targetDiagram s x t) (byGroup tag W d y) d
    Γ ⊢[PRAAx] rightMap R X k m m ≐ rightMap (matScale χ Y k k) R k k m := by
  dsimp only
  ipra_rw [restriction_eq_scale s x t I ε srcF srcG large] using [subst_rightMap]
  exact GaussianMatrixIntertwiner.scale _ (restriction_equivariant (branchDenominator s x t)
    (target_valid s x t) (incoming_valid s x t (nearRank x))
    (target_branches s x t srcF srcG large) (target_room s x t srcF srcG large)
    (tag_covers _ _) (assigned lowerProgram _ _ _ _ _) h)

#print axioms restriction_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
