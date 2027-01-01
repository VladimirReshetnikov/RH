import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingUnitBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchEquivariance

/-! # The terminal restriction for the inclusion W ↦ diag(W, 1)

Every last diagonal entry is one, so the character in the block
identity is trivial. The resulting equality holds for the computed
extension of an arbitrary family of lower matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingAction (byGroup operator)
open GaussianFillingBlocks (groups tag tag_covers)
open GaussianFillingBranch (finalBlocks unitExtension unitPivots unit_finalBlocks unit_weight_product)
open GaussianRationalRightMapRank (rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLiftCredit (levelWidth)
open TerminalRateDiagramRows (edgeRank blockWidth)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

theorem restriction_block_one (I ε : PTm 1) {F W : PTm 1}
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (h : let M := fullCount s.leftModulus x
      let r := pred (edgeRank s x t (nearRank x))
      Γ ⊢[PRAAx] finalBlocks (groups M r) F W (unitPivots M) M) :
    let d := slots s x t
    let y := blockWidth s x t
    let m := levelWidth s x t (nearRank x)
    let k := targetWidth s x t
    let R := restriction s x t I ε
    let X := operator (lastDiagram s x t) (byGroup tag F d y) d
    let Y := operator (targetDiagram s x t) (byGroup tag W d y) d
    Γ ⊢[PRAAx] rightMap R X k m m ≐ rightMap Y R k k m :=
  (restriction_block s x t I ε srcF srcG large h).eqTrans
    (unit_weight_product _ _ _ _ _ _ (tag_covers (fullCount s.leftModulus x) (blockWidth s x t)))

theorem restriction_unit (I ε W : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let M := fullCount s.leftModulus x
    let r := pred (edgeRank s x t (nearRank x))
    let F := unitExtension (groups M r) W M
    let d := slots s x t
    let y := blockWidth s x t
    let m := levelWidth s x t (nearRank x)
    let k := targetWidth s x t
    let R := restriction s x t I ε
    let X := operator (lastDiagram s x t) (byGroup tag F d y) d
    let Y := operator (targetDiagram s x t) (byGroup tag W d y) d
    Γ ⊢[PRAAx] rightMap R X k m m ≐ rightMap Y R k k m :=
  restriction_block_one s x t I ε srcF srcG large (unit_finalBlocks _ W _)

#print axioms restriction_block_one
#print axioms restriction_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
